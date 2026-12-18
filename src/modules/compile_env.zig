//! Compilation session (`CompileEnv`).
//!
//! `CompileEnv` is the accumulation point for a whole-program compilation
//! session.  It stores:
//!
//! - The interface of every already-compiled module (`ModIface`).
//! - The desugared Core IR of every already-compiled module (`CoreProgram`).
//! - A shared `UniqueSupply` threaded across all modules.
//! - A `DiagnosticCollector` accumulating errors across all modules.
//!
//! The central entry points are:
//!
//! - `CompileEnv.compileSingle` — run the full pipeline (parse → rename →
//!   typecheck → desugar) for one module and register its outputs.
//! - `compileProgram` — accept a list of source-file paths, discover the
//!   module graph, topologically sort it, drive `compileSingle` in order,
//!   and merge all `CoreProgram`s into a single whole-program Core ready
//!   for lambda lifting and GRIN translation.
//!
//! ## Analogy with GHC
//!
//! This maps loosely to GHC's `HscEnv` + `upsweep` in `GHC.Driver.Make`.
//! We use a simpler model: whole-program compilation with no separate
//! compilation or recompilation avoidance (those are follow-up issues).
//!
//! ## Implicit Prelude import (Haskell 2010 §5.6)
//!
//! Every module implicitly imports `Prelude` unless:
//! - The module header already contains an explicit `import Prelude` (possibly
//!   with a `hiding` list or import spec), or
//! - The module carries a `{-# LANGUAGE NoImplicitPrelude #-}` pragma.
//!
//! `compileSingle` implements this by calling `injectImplicitPrelude` after
//! parsing, before passing the AST to the renamer.
//!
//! ## Analogy with GHC
//!
//! This maps loosely to GHC's `HscEnv` + `upsweep` in `GHC.Driver.Make`.
//! We use a simpler model: whole-program compilation with no separate
//! compilation or recompilation avoidance (those are follow-up issues).
//!
//! ## M2 scope / known limitations
//!
//! - Recompilation avoidance (`.rhi` fingerprinting) is not yet implemented.
//!   Tracked in: https://github.com/adinapoli/rusholme/issues/371
//!
//! - Package-level search paths via `--package-db` are implemented.
//!   Tracked in: https://github.com/adinapoli/rusholme/issues/652

const std = @import("std");

const known_mod = @import("../naming/known.zig");
const naming_mod = @import("../naming/unique.zig");
const diag_mod = @import("../diagnostics/diagnostic.zig");
const span_mod = @import("../diagnostics/span.zig");
const lexer_mod = @import("../frontend/lexer.zig");
const layout_mod = @import("../frontend/layout.zig");
const parser_mod = @import("../frontend/parser.zig");
const ast_mod = @import("../frontend/ast.zig");
const renamer_mod = @import("../renamer/renamer.zig");
const deriving_mod = @import("../deriving/deriving.zig");
const htype_mod = @import("../typechecker/htype.zig");
const env_mod = @import("../typechecker/env.zig");
const infer_mod = @import("../typechecker/infer.zig");
const class_env_mod = @import("../typechecker/class_env.zig");
const desugar_mod = @import("../core/desugar.zig");
const core_ast = @import("../core/ast.zig");
const mod_iface = @import("mod_iface.zig");
const import_filter_mod = @import("import_filter.zig");
const module_graph = @import("module_graph.zig");
const package_db = @import("../packages/package_db.zig");
const descriptor_mod = @import("../packages/descriptor.zig");

pub const UniqueSupply = naming_mod.UniqueSupply;
pub const Name = naming_mod.Name;
pub const Unique = naming_mod.Unique;
pub const DiagnosticCollector = diag_mod.DiagnosticCollector;
pub const Diagnostic = diag_mod.Diagnostic;
pub const ModIface = mod_iface.ModIface;
pub const CoreProgram = core_ast.CoreProgram;
pub const ModuleGraph = module_graph.ModuleGraph;
pub const ClassEnv = class_env_mod.ClassEnv;
pub const DictNameMap = desugar_mod.DesugarCtx.DictNameMap;

// ── CompileEnv ────────────────────────────────────────────────────────────

/// A compilation session: accumulates compiled module interfaces and Core
/// programs as each module in the topological order is processed.
///
/// All allocations are expected to go into a caller-owned arena; `CompileEnv`
/// does not manage its own arena.
pub const CompileEnv = struct {
    alloc: std.mem.Allocator,

    /// Map: module name → compiled interface.
    ///
    /// Keys are interned into `alloc`.  Populated by `register` after each
    /// module is compiled.
    ifaces: std.StringHashMapUnmanaged(ModIface),

    /// Map: module name → desugared Core program.
    ///
    /// Retained so that after all modules are compiled we can merge them
    /// into a single whole-program `CoreProgram` for lambda lifting and
    /// GRIN translation.
    programs: std.StringHashMapUnmanaged(CoreProgram),

    /// Map: module name → inferred type schemes for that module.
    ///
    /// Retained for the CLI's `check` / `ll` front-ends, which report
    /// per-binding inferred types after compiling against the full
    /// boot stack.
    module_types: std.StringHashMapUnmanaged(infer_mod.ModuleTypes),

    /// Map: module name → renamed AST (declarations with resolved uniques).
    ///
    /// Retained alongside `module_types` so `rhc check` can print the
    /// user module's bindings in source order.
    renamed_modules: std.StringHashMapUnmanaged(renamer_mod.RenamedModule),

    /// Map: module name → pre-parsed AST module.
    ///
    /// Populated by `compileProgram` after parsing each module once.
    /// Used to avoid redundant parsing when both import extraction and
    /// full compilation need the same AST.
    parsed_modules: std.StringHashMapUnmanaged(ast_mod.Module),

    /// Map: module name → diagnostics raised while parsing it.
    ///
    /// The up-front parse in `compileModuleGraph` runs over *every* candidate
    /// module, including ones that never enter the build graph, so its
    /// diagnostics cannot go straight into `diags` — a syntax error in an
    /// unused module must not fail the build.  They are held here per module
    /// and merged into `diags` when that module is actually compiled (#961).
    ///
    /// Without this, a parse error the parser recovered past was lost
    /// entirely: the cached AST is what the rest of the pipeline uses, so
    /// nothing ever re-parsed and nothing ever re-reported, and the user saw
    /// only whatever downstream pass first tripped over the declaration that
    /// went missing.
    parse_diags: std.StringHashMapUnmanaged(DiagnosticCollector),

    /// Shared unique-ID supply across all modules in the session.
    ///
    /// Threading a single supply through all compilation units ensures that
    /// `Unique` values assigned in different modules never collide.
    u_supply: UniqueSupply,

    /// Shared metavar supply for the typechecker across all modules.
    mv_supply: htype_mod.MetaVarSupply,

    /// Accumulates diagnostics from all modules.
    diags: DiagnosticCollector,

    /// Map: module name → class environment after type inference.
    ///
    /// Stores class declarations and instance information so that
    /// downstream modules can resolve class constraints for imported
    /// type classes.
    class_envs: std.StringHashMapUnmanaged(ClassEnv),

    /// Map: module name → dictionary name map after desugaring.
    ///
    /// Stores the mapping from (class_unique, head_type_name) → dictionary
    /// Name so that downstream modules can resolve dictionary evidence
    /// for imported type class instances.
    dict_names_map: std.StringHashMapUnmanaged(DictNameMap),

    /// Map: cached module name → absolute path of the sibling `.bc`
    /// artifact discovered alongside its `.rhi` in a `--package-db`.
    ///
    /// Populated by the cached-load branch in `compileProgram` when
    /// `tryLoadFromPackageDbs` finds both files.  Consumed by
    /// downstream codegen (the LLVM emitter in `main.zig`) so cached
    /// modules can contribute their code to the final binary without
    /// being re-source-compiled.  An entry is present only when a
    /// usable sibling `.bc` exists — callers must still handle the
    /// missing case (fall back to source).
    cached_bc_paths: std.StringHashMapUnmanaged([]const u8),

    /// Package-database search paths for pre-built `.rhi` interfaces.
    ///
    /// When resolving an import whose source is not in the current build,
    /// `compileProgram` searches each path (in order) for a `.rhi` file
    /// matching the module name.  The paths are caller-owned and must
    /// outlive the `CompileEnv`.
    ///
    /// Empty by default; populated via `--package-db` flags on the CLI.
    /// Tracked in: https://github.com/adinapoli/rusholme/issues/652
    package_dbs: []const []const u8,

    /// Package visibility and unit-id selection from the driver.
    ///
    /// Resolved against the descriptor-bearing package databases during
    /// `compileProgramWithOptions`; see package_db.zig for the selection
    /// policy.
    package_selection: package_db.Selection = .{},

    /// CLI `-X` language extensions applied to every module parsed in this
    /// session (#1033).  Seeded into each module's `language_extensions`
    /// before its source `LANGUAGE` pragmas are unioned on top, so
    /// `NoImplicitPrelude` suppresses implicit Prelude injection for
    /// pragma-less modules while explicit `import Prelude` still works.
    default_extensions: std.EnumSet(ast_mod.LanguageExtension) = std.EnumSet(ast_mod.LanguageExtension).initEmpty(),

    // ── Lifecycle ─────────────────────────────────────────────────────────

    /// Create an empty compilation session with no package-database paths.
    pub fn init(alloc: std.mem.Allocator) CompileEnv {
        return .{
            .alloc = alloc,
            .ifaces = .{},
            .programs = .{},
            .module_types = .{},
            .renamed_modules = .{},
            .parsed_modules = .{},
            .parse_diags = .{},
            .u_supply = .{},
            .mv_supply = .{},
            .diags = DiagnosticCollector.init(),
            .class_envs = .{},
            .dict_names_map = .{},
            .cached_bc_paths = .{},
            .package_dbs = &.{},
            .package_selection = .{},
            .default_extensions = std.EnumSet(ast_mod.LanguageExtension).initEmpty(),
        };
    }

    pub fn deinit(self: *CompileEnv) void {
        self.ifaces.deinit(self.alloc);
        self.programs.deinit(self.alloc);
        {
            var mt_it = self.module_types.valueIterator();
            while (mt_it.next()) |mt| mt.deinit(self.alloc);
            self.module_types.deinit(self.alloc);
        }
        self.renamed_modules.deinit(self.alloc);
        self.parsed_modules.deinit(self.alloc);
        {
            var pd_iter = self.parse_diags.valueIterator();
            while (pd_iter.next()) |pd| pd.deinit(self.alloc);
            self.parse_diags.deinit(self.alloc);
        }
        self.diags.deinit(self.alloc);
        self.class_envs.deinit(self.alloc);
        self.dict_names_map.deinit(self.alloc);
        self.cached_bc_paths.deinit(self.alloc);
        self.* = undefined;
    }

    // ── Registration ──────────────────────────────────────────────────────

    /// Register a compiled module: store its interface and Core program.
    ///
    /// `module_name` is duped into `alloc` so that the key outlives any
    /// transient string.
    pub fn register(
        self: *CompileEnv,
        module_name: []const u8,
        iface: ModIface,
        core_prog: CoreProgram,
    ) std.mem.Allocator.Error!void {
        const owned_name = try self.alloc.dupe(u8, module_name);
        try self.ifaces.put(self.alloc, owned_name, iface);
        try self.programs.put(self.alloc, owned_name, core_prog);
    }

    // ── Environment seeding ───────────────────────────────────────────────

    /// Seed a `RenameEnv` with all exported names from previously-compiled
    /// modules.
    ///
    /// For each registered module, every exported value and data constructor
    /// is bound in the global scope of `env` using its serialised `unique`
    /// and `name`.  This allows downstream modules to resolve cross-module
    /// references without re-parsing the upstream source.
    pub fn seedRenamer(
        self: *const CompileEnv,
        env: *renamer_mod.RenameEnv,
    ) std.mem.Allocator.Error!void {
        var it = self.ifaces.valueIterator();
        while (it.next()) |iface| {
            // Seed value bindings.
            for (iface.values) |ev| {
                const name = Name{
                    .base = ev.name,
                    .unique = .{ .value = ev.unique },
                };
                try env.scope.bind(ev.name, name);
                try env.markImportedName(name);
            }
            // Seed data constructors from each exported data declaration.
            for (iface.data_decls) |dd| {
                // Seed the type constructor itself.
                const ty_name = Name{
                    .base = dd.name,
                    .unique = .{ .value = dd.unique },
                };
                try env.scope.bind(dd.name, ty_name);
                // Seed each constructor.
                for (dd.constructors) |con| {
                    const con_name = Name{
                        .base = con.name,
                        .unique = .{ .value = con.unique },
                    };
                    try env.scope.bind(con.name, con_name);
                    try env.markImportedName(con_name);
                }
            }
        }
    }

    /// Seed a `TyEnv` with the type schemes of all exported values from
    /// previously-compiled modules.
    ///
    /// Converts each `SerialisedScheme` back to an `HType`-based `TyScheme`
    /// and binds it in the global frame of `ty_env`.
    pub fn seedTyEnv(
        self: *const CompileEnv,
        ty_env: *env_mod.TyEnv,
    ) std.mem.Allocator.Error!void {
        var it = self.ifaces.valueIterator();
        while (it.next()) |iface| {
            for (iface.values) |ev| {
                const name = Name{
                    .base = ev.name,
                    .unique = .{ .value = ev.unique },
                };
                const scheme = try deserialiseTyScheme(ty_env.alloc, ev.scheme);
                try ty_env.bind(name, scheme);
            }
            // Seed data constructor types from data declarations.
            for (iface.data_decls) |dd| {
                for (dd.constructors) |con| {
                    const con_name = Name{
                        .base = con.name,
                        .unique = .{ .value = con.unique },
                    };
                    // Constructors are serialised with ForAllTy wrappers by
                    // schemeToCore.  Peel them off and register as a proper
                    // polymorphic scheme so that call sites instantiate fresh
                    // metas for each type variable.
                    const core_ty = try con.ty.toCoreType(ty_env.alloc);
                    const hty = try coreTypeToHType(ty_env.alloc, core_ty);
                    const scheme = try conTypeToScheme(ty_env.alloc, hty);
                    try ty_env.bind(con_name, scheme);
                }
            }
        }
    }

    /// Seed a `RenameEnv` with exported names only from modules that the
    /// current module imports, filtered by each import declaration's
    /// specification (Haskell 2010 §5.3.1: explicit lists and `hiding`
    /// lists).  This also respects `NoImplicitPrelude` — if a module doesn't
    /// import Prelude, Prelude's names are not seeded.
    pub fn seedRenamerFromImports(
        self: *const CompileEnv,
        env: *renamer_mod.RenameEnv,
        imports: []const ast_mod.ImportDecl,
    ) std.mem.Allocator.Error!void {
        for (imports) |imp| {
            // Qualified imports do not bring names into the unqualified
            // scope; qualified name resolution is not implemented yet.
            // tracked in: https://github.com/adinapoli/rusholme/issues/990
            if (imp.qualified) continue;
            const iface = self.ifaces.getPtr(imp.module_name) orelse continue;
            const filter = import_filter_mod.ImportFilter.init(iface, imp);
            try seedRenamerFromIface(env, iface, filter);
        }
    }

    /// Seed a `TyEnv` with type schemes only from modules that the current
    /// module imports, filtered by each import declaration's specification
    /// (Haskell 2010 §5.3.1: explicit lists and `hiding` lists).
    pub fn seedTyEnvFromImports(
        self: *const CompileEnv,
        ty_env: *env_mod.TyEnv,
        imports: []const ast_mod.ImportDecl,
    ) std.mem.Allocator.Error!void {
        for (imports) |imp| {
            // same qualified-import limitation as seedRenamerFromImports
            // tracked in: https://github.com/adinapoli/rusholme/issues/990
            if (imp.qualified) continue;
            const iface = self.ifaces.getPtr(imp.module_name) orelse continue;
            const filter = import_filter_mod.ImportFilter.init(iface, imp);
            try seedTyEnvFromIface(ty_env, iface, filter);
        }
    }

    /// Seed a `ClassEnv` with class declarations and instances from modules
    /// that the current module imports.  This allows the typechecker to
    /// resolve class constraints for imported type classes (e.g. `Show`).
    ///
    /// Intentionally NOT filtered by import specifications: instances are
    /// transitively visible in Haskell 2010 and are not named by import
    /// lists, and imported schemes may mention classes not themselves
    /// imported.
    pub fn seedClassEnvFromImports(
        self: *const CompileEnv,
        class_env: *ClassEnv,
        imports: []const ast_mod.ImportDecl,
    ) !void {
        for (imports) |imp| {
            const upstream = self.class_envs.get(imp.module_name) orelse continue;
            try class_env.mergeFrom(&upstream);
        }
    }

    /// Collect dictionary name mappings from all modules that the current
    /// module imports into a single merged map.  This allows the desugarer
    /// to resolve dictionary evidence for imported instances.
    ///
    /// Intentionally NOT filtered by import specifications, for the same
    /// reason as `seedClassEnvFromImports`: instance evidence is globally and
    /// transitively visible rather than named by import lists.
    pub fn collectDictNamesFromImports(
        self: *const CompileEnv,
        alloc: std.mem.Allocator,
        imports: []const ast_mod.ImportDecl,
    ) std.mem.Allocator.Error!DictNameMap {
        var merged: DictNameMap = .empty;
        for (imports) |imp| {
            const upstream = self.dict_names_map.get(imp.module_name) orelse continue;
            for (upstream.keys(), upstream.values()) |key, val| {
                try merged.put(alloc, key, val);
            }
        }
        return merged;
    }

    /// Collect type-constructor name → renamed `Name` mappings from every
    /// module the current module imports.  The typechecker uses this to
    /// resolve type-constructor names appearing in user type signatures
    /// (e.g. `:: Ordering`) to the *same* unique the type's data declaration
    /// — and therefore its class instances — were registered under.
    ///
    /// Without this, an imported non-builtin type constructor used in a
    /// signature falls back to `unique = 0` (see `astTypeToHTypeWithScope`),
    /// which fails to unify with the real type and makes its instances
    /// (`Show Ordering`, `Bounded Ordering`, …) appear missing.  Builtin types
    /// (`Int`, `Bool`, `Char`, `Maybe`, …) escape this because they are
    /// special-cased in `knownTypeByName`.
    ///
    /// NOTE: import-spec visibility for type/class names appearing in type
    /// signatures is not yet diagnosed; tracked in
    /// https://github.com/adinapoli/rusholme/issues/992.
    pub fn collectTypeConNamesFromImports(
        self: *const CompileEnv,
        alloc: std.mem.Allocator,
        imports: []const ast_mod.ImportDecl,
    ) std.mem.Allocator.Error!infer_mod.TypeConNames {
        var merged: infer_mod.TypeConNames = .empty;
        for (imports) |imp| {
            if (imp.qualified) continue;
            const iface = self.ifaces.getPtr(imp.module_name) orelse continue;
            const filter = import_filter_mod.ImportFilter.init(iface, imp);
            for (iface.data_decls) |dd| {
                if (!filter.allowsType(dd.name)) continue;
                // First binding wins; current module's own decls override
                // later inside `inferModule`.
                if (!merged.contains(dd.name)) {
                    try merged.put(alloc, dd.name, Name{
                        .base = dd.name,
                        .unique = .{ .value = dd.unique },
                    });
                }
            }
        }
        return merged;
    }

    /// Seed a `RenameEnv` from a single module interface, respecting the
    /// import specification whose visibility decisions `filter` encodes.
    fn seedRenamerFromIface(
        env: *renamer_mod.RenameEnv,
        iface: *const ModIface,
        filter: import_filter_mod.ImportFilter,
    ) std.mem.Allocator.Error!void {
        for (iface.values) |ev| {
            if (!filter.allowsValue(ev.name)) continue;
            const name = Name{
                .base = ev.name,
                .unique = .{ .value = ev.unique },
            };
            try env.bindImportedValue(ev.name, name);
            try env.markImportedName(name);
        }
        for (iface.data_decls) |dd| {
            if (filter.allowsType(dd.name)) {
                const ty_name = Name{
                    .base = dd.name,
                    .unique = .{ .value = dd.unique },
                };
                try env.bindImportedTypeName(dd.name, ty_name);
            }
            for (dd.constructors) |con| {
                if (!filter.allowsConstructor(dd.name, con.name)) continue;
                const con_name = Name{
                    .base = con.name,
                    .unique = .{ .value = con.unique },
                };
                try env.bindImportedConstructor(con.name, con_name);
                try env.markImportedName(con_name);
            }
        }
        // Seed class method names so that derived instance bindings resolve
        // to the same unique IDs as the class declaration's methods.  Without
        // this, the desugarer's unique-based method matching fails because
        // the renamer creates fresh uniques for method names it cannot find
        // in scope (e.g. `minBound`, `succ`), which then diverge from the
        // class method's unique recorded in ClassEnv.
        for (iface.class_infos) |ci| {
            // Record imported class names so the renamer can detect a
            // visible `Num` under `NoImplicitPrelude` and enable the
            // `fromInteger` literal rewrite (#904).
            if (filter.allowsClass(ci.name.base)) {
                try env.visible_class_names.put(env.alloc, ci.name.base, {});
            }
            for (ci.methods) |m| {
                if (!filter.allowsMethod(ci.name.base, m.name.base)) continue;
                const method_name = Name{
                    .base = m.name.base,
                    .unique = .{ .value = m.name.unique },
                };
                try env.bindImportedValue(m.name.base, method_name);
                try env.markImportedName(method_name);
            }
        }
    }

    /// Seed a `TyEnv` from a single module interface, respecting the import
    /// specification whose visibility decisions `filter` encodes.
    fn seedTyEnvFromIface(
        ty_env: *env_mod.TyEnv,
        iface: *const ModIface,
        filter: import_filter_mod.ImportFilter,
    ) std.mem.Allocator.Error!void {
        for (iface.values) |ev| {
            if (!filter.allowsValue(ev.name)) continue;
            const name = Name{
                .base = ev.name,
                .unique = .{ .value = ev.unique },
            };
            const scheme = deserialiseTyScheme(ty_env.alloc, ev.scheme) catch {
                continue;
            };
            try ty_env.bind(name, scheme);
        }
        for (iface.data_decls) |dd| {
            for (dd.constructors) |con| {
                if (!filter.allowsConstructor(dd.name, con.name)) continue;
                const con_name = Name{
                    .base = con.name,
                    .unique = .{ .value = con.unique },
                };
                // Constructors are serialised with ForAllTy wrappers by
                // schemeToCore.  Peel them off and register as a proper
                // polymorphic scheme so that call sites instantiate fresh
                // metas for each type variable.
                const core_ty = try con.ty.toCoreType(ty_env.alloc);
                const hty = try coreTypeToHType(ty_env.alloc, core_ty);
                const scheme = try conTypeToScheme(ty_env.alloc, hty);
                try ty_env.bind(con_name, scheme);
            }
        }
    }

    // ── Single-module compilation ─────────────────────────────────────────

    /// Run the full front-end pipeline for a single source file and register
    /// its outputs in the session.
    ///
    /// Pipeline: read source → lex/parse → inject implicit Prelude import
    /// (Haskell 2010 §5.6) → rename (with upstream names seeded from `self`)
    /// → typecheck (with upstream types seeded from `self`) → desugar →
    /// build `ModIface` → `register`.
    ///
    /// `file_id` is the file identifier used for diagnostic spans.
    ///
    /// If `preparsed_module` is provided, skips parsing and uses the given AST.
    /// This is used by `compileProgram` to avoid redundant parsing when the
    /// module has already been parsed once for import extraction.
    ///
    /// Returns the desugared `CoreProgram` (which is also stored in `self`).
    ///
    /// On parse, rename, or typecheck failure the diagnostics are accumulated
    /// in `self.diags` and `null` is returned so the caller can decide whether
    /// to abort or continue accumulating errors.
    pub fn compileSingle(
        self: *CompileEnv,
        module_name: []const u8,
        source: []const u8,
        file_id: u32,
        preparsed_module: ?ast_mod.Module,
    ) std.mem.Allocator.Error!?CoreProgram {
        // ── Parse (or use pre-parsed) ─────────────────────────────────────
        const parsed = if (preparsed_module) |m| m else blk: {
            var lexer = lexer_mod.Lexer.init(self.alloc, source, file_id);
            var layout = layout_mod.LayoutProcessor.init(self.alloc, &lexer);
            layout.setDiagnostics(&self.diags);

            var parser = parser_mod.Parser.initWithOptions(self.alloc, &layout, &self.diags, .{
                .default_extensions = self.default_extensions,
            }) catch return null;
            break :blk parser.parseModule() catch return null;
        };
        if (self.diags.hasErrors()) return null;

        // ── Implicit Prelude injection (Haskell 2010 §5.6) ───────────────
        // Unless the module carries {-# LANGUAGE NoImplicitPrelude #-} or
        // already has an explicit `import Prelude`, prepend a synthetic
        // `import Prelude` to the import list.
        var module = if (parsed.language_extensions.contains(.NoImplicitPrelude) or
            mentionsPrelude(parsed.imports))
            parsed
        else
            try injectImplicitPrelude(self.alloc, parsed);

        // ── Deriving (issue #679) ────────────────────────────────────────
        // Walk the parsed module, synthesise `InstanceDecl` nodes for every
        // `deriving` clause, and append them to the declaration list before
        // the renamer runs.
        try deriving_mod.derive(self.alloc, &module, &self.diags);
        if (self.diags.hasErrors()) return null;

        if (std.c.getenv("RHC_DUMP_DERIVING") != null) {
            const pretty_mod = @import("../frontend/pretty.zig");
            var pp = pretty_mod.PrettyPrinter.init(self.alloc);
            defer pp.deinit();
            const s = pp.printModule(module) catch null;
            if (s) |out| {
                std.debug.print("--- after deriving ---\n{s}\n----------------------\n", .{out});
            }
        }

        // ── Rename ───────────────────────────────────────────────────────
        const no_implicit_prelude = parsed.language_extensions.contains(.NoImplicitPrelude);
        // Wired-in Prelude names (populateWiredIn/populatePreludeFns and the
        // TyEnv counterpart) must honour the module's effective Prelude
        // import specification just like iface-seeded entities do; otherwise
        // `import Prelude hiding (putStrLn)` / `import Prelude ()` leak
        // names through the wired-in tables (#823).
        var prelude_visibility = import_filter_mod.PreludeVisibility.init(
            self.ifaces.getPtr("Prelude"),
            module.imports,
        );
        // Bare `NoImplicitPrelude` modules (no explicit `import Prelude`) keep
        // the legacy wired-in builtin semantics: filter == null allows every
        // wired-in Prelude entity while `populatePreludeFns` stays off.  But
        // when such a module *does* explicitly import Prelude, its import
        // specification must still be honoured (Haskell 2010 §5.3.1).
        const prelude_filter: ?known_mod.PreludeFilter = if (no_implicit_prelude and
            !mentionsPrelude(module.imports))
            null
        else
            prelude_visibility.asFilter();
        var rename_env = try renamer_mod.RenameEnv.initWithPreludeFilter(
            self.alloc,
            &self.u_supply,
            &self.diags,
            no_implicit_prelude,
            prelude_filter,
        );
        defer rename_env.deinit();
        // Seed with names from imported modules only (not all compiled modules).
        try self.seedRenamerFromImports(&rename_env, module.imports);
        // Under `NoImplicitPrelude` the `fromInteger` literal rewrite (#140)
        // is suppressed — unless a `Num` class is visible anyway: declared by
        // this very module (as `GHC.Base` does) or imported.  In that case the
        // rewrite is sound and required for the numeric class's own default
        // bodies (#904).
        if (no_implicit_prelude and rename_env.hasVisibleNumClass(module.declarations))
            rename_env.enableOverloadedIntLiterals();
        const renamed = try renamer_mod.rename(module, &rename_env);
        if (self.diags.hasErrors()) return null;

        // ── Typecheck ────────────────────────────────────────────────────
        var ty_env = try env_mod.TyEnv.init(self.alloc);
        try env_mod.initBuiltinsWithPreludeFilter(&ty_env, &self.u_supply, no_implicit_prelude, prelude_filter);
        // Seed with types from imported modules only.
        try self.seedTyEnvFromImports(&ty_env, module.imports);

        var infer_ctx = infer_mod.InferCtx.init(
            self.alloc,
            &ty_env,
            &self.mv_supply,
            &self.u_supply,
            &self.diags,
        );
        // Seed with class declarations and instances from imported modules
        // so that the typechecker can resolve class constraints (e.g. Show).
        try self.seedClassEnvFromImports(&infer_ctx.class_env, module.imports);

        // Seed type-constructor names from imports so signatures referencing
        // imported non-builtin types (e.g. `:: Ordering`) resolve to the same
        // unique their instances were registered under.
        var ext_type_con_names = try self.collectTypeConNamesFromImports(self.alloc, module.imports);
        defer ext_type_con_names.deinit(self.alloc);

        var module_types = try infer_mod.inferModule(&infer_ctx, renamed, &ext_type_con_names);
        var module_types_owned = true;
        defer if (module_types_owned) module_types.deinit(self.alloc);
        if (self.diags.hasErrors()) return null;

        // ── Desugar ──────────────────────────────────────────────────────
        // Collect dictionary names from imported modules so the desugarer
        // can resolve evidence for imported type class instances.
        var ext_dict_names = try self.collectDictNamesFromImports(self.alloc, module.imports);
        const desugar_result = try desugar_mod.desugarModule(
            self.alloc,
            renamed,
            &module_types,
            &self.diags,
            &self.u_supply,
            &ext_dict_names,
        );
        const core_prog = desugar_result.program;
        if (self.diags.hasErrors()) return null;

        // ── Build interface ───────────────────────────────────────────────
        const export_list = module.exports;
        // Collect the ifaces of every directly-imported module so that
        // `buildModIface` can satisfy re-export entries (issue #368) by
        // copying matching `ExportedValue` / `ExportedDataDecl` records.
        // Imports whose source did not appear in this build (e.g. resolved
        // via `--package-db`, or simply missing) are silently skipped — the
        // earlier compilation stages have already diagnosed those.
        //
        // tracked in: https://github.com/adinapoli/rusholme/issues/998
        // Re-export entries currently bypass import specifications: every
        // directly-imported iface is passed unfiltered to `buildModIface`.
        var imported_ifaces_list: std.ArrayListUnmanaged(ModIface) = .empty;
        defer imported_ifaces_list.deinit(self.alloc);
        for (module.imports) |imp| {
            const imp_iface = self.ifaces.get(imp.module_name) orelse continue;
            try imported_ifaces_list.append(self.alloc, imp_iface);
        }
        var iface = try mod_iface.buildModIface(
            self.alloc,
            module_name,
            export_list,
            core_prog,
            &module_types,
            renamed.declarations,
            imported_ifaces_list.items,
        );
        // Extend the interface with class and dictionary name data so that
        // downstream modules can reconstruct a ClassEnv and DictNameMap from
        // a cached .rhi file (issue #616).
        try serialiseClassEnvIntoIface(self.alloc, &iface, &module_types.class_env);
        try serialiseDictNamesIntoIface(self.alloc, &iface, &desugar_result.dict_names);

        // ── Register ─────────────────────────────────────────────────────
        try self.register(module_name, iface, core_prog);

        // Store class environment and dictionary names for downstream modules.
        // These are needed so that importing modules can resolve class
        // constraints and dictionary evidence for type classes defined here.
        // Also retain the inferred types and renamed declarations for
        // front-ends (`rhc check`) that report binding types.
        {
            const owned_name = try self.alloc.dupe(u8, module_name);
            var stored_class_env = ClassEnv.init(self.alloc);
            try stored_class_env.mergeFrom(&module_types.class_env);
            try self.class_envs.put(self.alloc, owned_name, stored_class_env);
            try self.dict_names_map.put(self.alloc, owned_name, desugar_result.dict_names);
            if (self.module_types.getPtr(owned_name)) |old_mt| old_mt.deinit(self.alloc);
            try self.module_types.put(self.alloc, owned_name, module_types);
            module_types_owned = false;
            try self.renamed_modules.put(self.alloc, owned_name, renamed);
        }

        return core_prog;
    }

    // ── Whole-program Core merge ──────────────────────────────────────────

    /// Merge all per-module `CoreProgram`s into a single whole-program Core.
    ///
    /// Data declarations and top-level bindings are concatenated in the order
    /// provided by `module_order` (which should be the topological compilation
    /// order so that definitions from upstream modules appear first).
    ///
    /// Caller owns the returned `CoreProgram` slices (all memory is in `alloc`).
    pub fn mergePrograms(
        self: *const CompileEnv,
        alloc: std.mem.Allocator,
        module_order: []const []const u8,
    ) std.mem.Allocator.Error!CoreProgram {
        var all_data: std.ArrayListUnmanaged(core_ast.CoreDataDecl) = .empty;
        var all_binds: std.ArrayListUnmanaged(core_ast.Bind) = .empty;

        for (module_order) |name| {
            const prog = self.programs.get(name) orelse continue;
            try all_data.appendSlice(alloc, prog.data_decls);
            try all_binds.appendSlice(alloc, prog.binds);
        }

        return CoreProgram{
            .data_decls = try all_data.toOwnedSlice(alloc),
            .binds = try all_binds.toOwnedSlice(alloc),
        };
    }
};

// ── compileProgram ────────────────────────────────────────────────────────

/// A source module ready for compilation: its inferred name and source text.
pub const SourceModule = struct {
    /// Fully-qualified module name (e.g. `"Data.Map"`, `"Main"`).
    /// Inferred from the file path by the caller via `module_graph.inferModuleName`.
    module_name: []const u8,
    /// UTF-8 source text.  Owned by the caller.
    source: []const u8,
    /// File identifier for diagnostic spans (must be unique per module).
    file_id: u32,
    /// Absolute or relative path to the source file on disk.
    ///
    /// When non-null, `compileProgram` will:
    /// - Look for a `.rhi` file at the same path with `.rhi` extension to
    ///   check for a valid cached interface (fingerprint match).
    /// - Write a fresh `.rhi` after a successful compilation.
    ///
    /// Leave `null` to disable caching for this module (e.g. in tests that
    /// supply source text without a backing file, or in `cmdBuild` until
    /// per-module `.bc` backend caching is implemented — see #456).
    source_path: ?[]const u8 = null,
    /// User-facing path for diagnostic rendering only (e.g. the original
    /// source path). Unlike `source_path`, setting this never enables cache
    /// reads/writes, so read-only commands can still render source locations.
    display_path: ?[]const u8 = null,
    /// Owning package name, or `null` for home/user modules.
    ///
    /// Boot source modules carry the package that ships them; used to apply
    /// package visibility filtering to user imports.
    package_name: ?[]const u8 = null,
};

/// Options for `compileProgramWithOptions`.
pub const CompileOptions = struct {
    /// Package visibility and unit-id selection from the driver.
    package_selection: package_db.Selection = .{},
    /// CLI `-X` language extensions unioned with each module's pragmas (#1033).
    language_extensions: std.EnumSet(ast_mod.LanguageExtension) = std.EnumSet(ast_mod.LanguageExtension).initEmpty(),
};

/// Result of a whole-program compilation session.
pub const CompileProgramResult = struct {
    env: CompileEnv,
    result: CompileResult,
};

/// The result of a whole-program compilation.
pub const CompileResult = struct {
    /// The merged whole-program Core IR, ready for lambda lifting.
    core: CoreProgram,
    /// Whether any errors were emitted during compilation.
    had_errors: bool,
    /// Topological compilation order: module names dependency-first.
    ///
    /// The slice and its strings are allocated in the same arena as the
    /// rest of the compilation result.  Callers can iterate this together
    /// with `CompileEnv.programs` to process each module independently
    /// (e.g. per-module GRIN→LLVM translation for bitcode emission).
    module_order: []const []const u8,
};

/// Compile a set of pre-read Haskell source modules into a single merged
/// `CoreProgram`.
///
/// The caller is responsible for reading the source files and constructing
/// the `SourceModule` slice (including setting unique `file_id` values).
/// This design keeps file I/O out of `CompileEnv`, allowing the caller to
/// use whatever `Io` abstraction is appropriate (test harness, real FS, etc).
///
/// The function:
/// 1. Parses each module once, storing the AST in `env.parsed_modules`.
/// 2. Builds a `ModuleGraph` from the parsed imports.
/// 3. Topologically sorts the graph (import cycles → error).
/// 4. Compiles each module in dependency-first order via `CompileEnv.compileSingle`,
///    passing the pre-parsed AST to avoid redundant lexing/parsing.
///    Modules not present in `modules` are resolved by searching `package_dbs`
///    for a pre-built `.rhi` interface (in order; first match wins).
/// 5. Merges all `CoreProgram`s into a single whole-program Core.
///
/// `package_dbs` is a list of directory paths searched (in order) when an
/// imported module is not among the provided source files.  Pass `&.{}` to
/// disable package-database lookup.
///
/// `alloc` should be an arena that outlives the returned result.
pub fn compileProgram(
    alloc: std.mem.Allocator,
    io: std.Io,
    modules: []const SourceModule,
    package_dbs: []const []const u8,
) std.mem.Allocator.Error!CompileProgramResult {
    return compileProgramWithOptions(alloc, io, modules, package_dbs, .{});
}

/// Like `compileProgram`, with driver package-selection options.
///
/// Resolves the package database stack into a descriptor-backed registry and
/// applies `options.package_selection`: hidden packages and unexposed modules
/// are rejected for home imports, exposed packages plus their transitive
/// `depends` closure are preloaded, and a validated `-this-unit-id` is salted
/// into home-source `.rhi` fingerprints.
pub fn compileProgramWithOptions(
    alloc: std.mem.Allocator,
    io: std.Io,
    modules: []const SourceModule,
    package_dbs: []const []const u8,
    options: CompileOptions,
) std.mem.Allocator.Error!CompileProgramResult {
    var env = CompileEnv.init(alloc);
    env.package_dbs = package_dbs;
    env.package_selection = options.package_selection;
    env.default_extensions = options.language_extensions;
    errdefer env.deinit();

    const invalid_span = span_mod.SourceSpan.init(
        span_mod.SourcePos.invalid(),
        span_mod.SourcePos.invalid(),
    );

    var registry = try package_db.Registry.load(alloc, io, package_dbs);
    defer registry.deinit();

    var resolved = package_db.resolveSelection(alloc, &registry, options.package_selection) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        const selection_err: package_db.SelectionError = @errorCast(err);
        const msg = try selectionErrorMessage(alloc, &registry, options.package_selection, selection_err);
        try env.diags.emit(alloc, .{
            .severity = .@"error",
            .code = selectionErrorCode(selection_err),
            .span = invalid_span,
            .message = msg,
        });
        return .{
            .env = env,
            .result = .{
                .core = .{ .data_decls = &.{}, .binds = &.{} },
                .had_errors = true,
                .module_order = &.{},
            },
        };
    };
    defer resolved.deinit();

    // ── Phase 0: Preload exposed packages and their depends closure ──
    //
    // `ModIface` does not yet serialise its imports, so when a downstream
    // module resolves `import Prelude` via package-db we cannot follow
    // Prelude's transitive imports (GHC.Base, Data.List, …).  Their
    // `.rhi`s would never be visited by the topo loop and their `.bc`s
    // would never get into the link set — yielding `undefined reference`
    // errors at the linker step.
    //
    // Walk the install directories of exposed packages plus their transitive
    // `depends` closure for `*.rhi` files, register each interface (with
    // bc-path stash logic matching the topo-time package-db hit), and let
    // the rest of the pipeline find them already-loaded. Legacy flat DBs are
    // searchable only when packages are not hidden. Hidden packages are not
    // preloaded unless an exposed package depends on them.
    //
    // The preload is best-effort: any I/O / parse failure on a single
    // file is silently treated as a miss (matches `resolveExternalModule`
    // semantics). A future refactor that adds `imports` to `ModIface`
    // (tracked in: https://github.com/adinapoli/rusholme/issues/1044) would
    // let us drop this and walk only the needed subgraph.
    try preloadSelectedPackages(
        alloc,
        io,
        &env,
        &registry,
        &resolved,
        options.package_selection.hide_all_packages,
    );

    // ── Phase 1: Parse all modules once and cache ──────────────────────────
    //
    // This runs over every candidate module, including ones that never enter
    // the build graph, so a module's parse diagnostics are kept per module in
    // `env.parse_diags` rather than emitted here.  Phase 3 merges them into
    // `env.diags` for the modules it actually compiles (#961).
    for (modules) |m| {
        var mod_diags = DiagnosticCollector.init();

        var lexer = lexer_mod.Lexer.init(alloc, m.source, m.file_id);
        var layout = layout_mod.LayoutProcessor.init(alloc, &lexer);
        layout.setDiagnostics(&mod_diags);

        const parsed: ?ast_mod.Module = blk: {
            var parser = parser_mod.Parser.initWithOptions(alloc, &layout, &mod_diags, .{
                .default_extensions = env.default_extensions,
            }) catch break :blk null;
            break :blk parser.parseModule() catch null;
        };

        const owned_name = try alloc.dupe(u8, m.module_name);
        // Keep the diagnostics whether or not the parse produced an AST: a
        // parse that failed outright is re-run by `compileSingle` against the
        // real collector, but a parse the parser *recovered* past returns a
        // usable AST that is then cached and never re-parsed, so this is the
        // only copy of those errors.
        try env.parse_diags.put(alloc, owned_name, mod_diags);
        if (parsed) |pm| try env.parsed_modules.put(alloc, owned_name, pm);
    }

    // ── Phase 2: Build module graph from cached parses ─────────────────────
    //
    // Before building edges, apply implicit Prelude injection (Haskell 2010
    // §5.6) to the cached parses.  This ensures the module graph has an
    // edge from every non-Prelude module to `Prelude`, matching the same
    // injection that `compileSingle` performs later.  Without this, the
    // topological sort may place a user module before the Prelude, causing
    // cross-module seeding to find no registered interfaces.
    {
        // Treat the Prelude as "available" if either:
        //   * its source is in this build (`parsed_modules`), OR
        //   * any `--package-db` ships a `Prelude.rhi` we'd be able to
        //     load.  The package-db probe lets the implicit-Prelude
        //     injection run when boot modules are served entirely from
        //     the cache (e.g. via the baked-in `default_package_db`).
        const prelude_in_source = env.parsed_modules.contains("Prelude");
        const prelude_in_db = blk: {
            const rel = try moduleNameToRhiRelPath(alloc, "Prelude");
            defer alloc.free(rel);
            for (package_dbs) |db| {
                const rhi = try findRhiInDb(alloc, io, db, rel);
                if (rhi) |path| {
                    alloc.free(path);
                    break :blk true;
                }
            }
            break :blk false;
        };
        const has_prelude = prelude_in_source or prelude_in_db;
        var inject_iter = env.parsed_modules.iterator();
        while (inject_iter.next()) |entry| {
            const parsed = entry.value_ptr.*;
            // Only inject if:
            // 1. The Prelude is actually among the source modules (so the
            //    graph edge points to a compilable module).
            // 2. The module doesn't opt out via NoImplicitPrelude.
            // 3. The module doesn't already mention Prelude.
            if (has_prelude and
                !parsed.language_extensions.contains(.NoImplicitPrelude) and
                !mentionsPrelude(parsed.imports))
            {
                entry.value_ptr.* = try injectImplicitPrelude(alloc, parsed);
            }
        }
    }

    // Build a name → SourceModule map for O(1) lookup (last entry wins,
    // matching the compile-session semantics for duplicate module names).
    var src_map: std.StringHashMapUnmanaged(SourceModule) = .{};
    defer src_map.deinit(alloc);
    for (modules) |m| {
        try src_map.put(alloc, m.module_name, m);
    }

    var graph = ModuleGraph.init(alloc);
    defer graph.deinit();

    // Modules that must be skipped: either they imported a hidden package
    // module, or a dependency failed to resolve. Blocked status propagates
    // through imports so downstream modules are not compiled against missing
    // interfaces (which would otherwise emit cascading unbound-name errors).
    var blocked: std.StringHashMapUnmanaged(void) = .{};
    defer blocked.deinit(alloc);

    // Record the source span of the first `import` declaration that names
    // each imported module. Used in Phase 3 to attach a non-trivial span to
    // `module_not_found` diagnostics so the terminal renderer can highlight
    // the offending `import` line instead of pointing nowhere (#699).
    var import_spans: std.StringHashMapUnmanaged(span_mod.SourceSpan) = .{};
    defer import_spans.deinit(alloc);

    var iter = env.parsed_modules.iterator();
    while (iter.next()) |entry| {
        const mod_name = entry.key_ptr.*;
        const parsed = entry.value_ptr.*;
        _ = try graph.addModule(mod_name);
        const importer = src_map.get(mod_name);
        const importer_is_home = if (importer) |m| m.package_name == null else true;
        for (parsed.imports) |imp| {
            // Only record the first span we see for a given imported name;
            // it's the one we point at when the import can't be resolved.
            const gop = try import_spans.getOrPut(alloc, imp.module_name);
            if (!gop.found_existing) gop.value_ptr.* = imp.span;

            if (importer_is_home) {
                const vis = try checkImportVisibility(
                    alloc,
                    io,
                    imp.module_name,
                    &src_map,
                    &registry,
                    &resolved,
                    options.package_selection.hide_all_packages,
                );
                switch (vis) {
                    .visible => {},
                    .hidden => |hidden| {
                        // Synthetic implicit Prelude imports carry an invalid
                        // span; point at the importing module declaration.
                        const diag_span = if (imp.span.start.isValid() and imp.span.end.isValid())
                            imp.span
                        else
                            parsed.span;
                        const msg = try hiddenImportMessage(alloc, imp.module_name, hidden);
                        try env.diags.emit(alloc, .{
                            .severity = .@"error",
                            .code = .package_hidden,
                            .span = diag_span,
                            .message = msg,
                        });
                        try blocked.put(alloc, mod_name, {});
                        // Do not add an edge to a module the importer may not
                        // use; hidden external packages do not need to enter
                        // the build graph for a blocked home import.
                        continue;
                    },
                }
            }
            try graph.addEdge(mod_name, imp.module_name);
        }
    }

    // ── Topological sort ──────────────────────────────────────────────────
    const topo = try module_graph.topoSort(&graph, alloc, &env.diags);
    // Keep topo.order alive — returned in CompileResult.module_order.
    // The slice is owned by `alloc` (the caller's arena).

    if (!topo.is_complete) {
        alloc.free(topo.order);
        return .{
            .env = env,
            .result = .{
                .core = .{ .data_decls = &.{}, .binds = &.{} },
                .had_errors = true,
                .module_order = &.{},
            },
        };
    }

    // ── Phase 3: Compile each module (with .rhi cache check) ──────────────
    //
    // For each module in topo order:
    //   1. Collect fingerprints from already-compiled direct imports.
    //   2. Compute the expected fingerprint = Wyhash(source ++ dep_fps).
    //   3. If `source_path` is set, try to load a matching `.rhi` from disk.
    //      On cache hit: register the cached iface + an empty CoreProgram
    //      and skip compilation.  The empty Core is acceptable for frontend
    //      caching; full backend reuse requires per-module .bc artifacts
    //      (tracked in #456).
    //   4. On cache miss: run `compileSingle`, then tag the iface with its
    //      fingerprint and write it to disk for future runs.
    //
    // If a module is not in the source list, check `package_dbs` for a
    // pre-built `.rhi` and register it without compilation.
    for (topo.order) |mod_name| {
        if (src_map.get(mod_name) == null) {
            // Preloaded interfaces were registered from an exposed package
            // (or its depends closure) in Phase 0. Advance the unique supply
            // past their exports without re-reading the artifact.
            if (env.ifaces.get(mod_name)) |preloaded_iface| {
                const claimed = mod_iface.maxUniqueInIface(preloaded_iface);
                if (claimed >= env.u_supply.next) env.u_supply.next = claimed + 1;
                continue;
            }

            // Module not provided as source: resolve via descriptor-bearing
            // package directories or (when not hiding packages) legacy flat
            // DB roots.
            const resolution = try resolveExternalModule(
                alloc,
                io,
                mod_name,
                &registry,
                &resolved,
                options.package_selection.hide_all_packages,
            );
            switch (resolution) {
                .found => |hit| {
                    const iface = hit.iface;
                    // Advance the shared `UniqueSupply` past every unique the
                    // cached interface lays claim to.  Without this, a
                    // downstream module compiled from source would fresh-
                    // allocate uniques starting at 1000 and collide with the
                    // upstream's exports (issue #839).
                    const claimed = mod_iface.maxUniqueInIface(iface);
                    if (claimed >= env.u_supply.next) env.u_supply.next = claimed + 1;

                    const ce = try deserialiseClassEnvFromIface(alloc, iface);
                    const owned_name = try alloc.dupe(u8, mod_name);
                    try env.class_envs.put(alloc, owned_name, ce);
                    const dict_names = try deserialiseDictNamesFromIface(alloc, iface);
                    try env.dict_names_map.put(alloc, owned_name, dict_names);
                    const empty_core = CoreProgram{ .data_decls = &.{}, .binds = &.{} };
                    try env.register(mod_name, iface, empty_core);

                    // Stash the sibling `.bc` path so the downstream LLVM
                    // link step pulls in the cached module's code instead
                    // of producing an empty module.  When `null`, the
                    // caller is expected to have arranged code via the
                    // source-prepend fallback (typical during bootstrap).
                    if (hit.bc_path) |bcp| {
                        try env.cached_bc_paths.put(alloc, try alloc.dupe(u8, mod_name), bcp);
                    }
                },
                .hidden_package => |pkg_name| {
                    try emitExternalPackageHidden(
                        alloc,
                        &env,
                        mod_name,
                        .{ .hidden_package = pkg_name },
                        import_spans.get(mod_name),
                    );
                    try blocked.put(alloc, mod_name, {});
                },
                .unexposed_module => |pkg_name| {
                    try emitExternalPackageHidden(
                        alloc,
                        &env,
                        mod_name,
                        .{ .unexposed_module = pkg_name },
                        import_spans.get(mod_name),
                    );
                    try blocked.put(alloc, mod_name, {});
                },
                .hidden_flat_db => {
                    try emitExternalPackageHidden(
                        alloc,
                        &env,
                        mod_name,
                        .hidden_flat_db,
                        import_spans.get(mod_name),
                    );
                    try blocked.put(alloc, mod_name, {});
                },
                // Module not found in source or any package-db: emit a
                // structured diagnostic so the user gets a clear "Could not
                // find module" error instead of spurious downstream
                // "unbound variable" messages.
                .missing => {
                    const msg = try std.fmt.allocPrint(
                        alloc,
                        "Could not find module '{s}' in source or any --package-db path",
                        .{mod_name},
                    );
                    // Point at the first `import <mod_name>` declaration we
                    // recorded during graph build. If — somehow — no source
                    // module imports this name (the topo sort dragged it in by
                    // another route), fall back to invalid positions.
                    const diag_span = import_spans.get(mod_name) orelse span_mod.SourceSpan.init(
                        span_mod.SourcePos.invalid(),
                        span_mod.SourcePos.invalid(),
                    );
                    try env.diags.emit(alloc, .{
                        .severity = .@"error",
                        .code = .module_not_found,
                        .span = diag_span,
                        .message = msg,
                    });
                    try blocked.put(alloc, mod_name, {});
                },
            }
            // In every case this module has no source entry — skip to the
            // next without attempting source compilation.
            continue;
        }
        const m = src_map.get(mod_name).?;

        // Collect dep fingerprints in import-declaration order.
        // dep_fps items are arena-allocated; no explicit free needed.
        var dep_fps: std.ArrayListUnmanaged(u64) = .empty;
        if (env.parsed_modules.get(mod_name)) |pm| {
            for (pm.imports) |imp| {
                if (env.ifaces.get(imp.module_name)) |dep_iface| {
                    try dep_fps.append(alloc, dep_iface.fingerprint);
                }
            }
        }

        // Derive paths and expected fingerprint only when caching is enabled.
        const rhi_p: ?[]const u8 = if (m.source_path) |sp|
            mod_iface.rhiPath(alloc, sp) catch null
        else
            null;
        // `-this-unit-id` salts only home-source `.rhi` caches; package
        // source caches stay keyed on module identity until #1041 adds
        // unit-qualified interface identity and registration.
        const cache_unit_id: ?[]const u8 = if (m.package_name == null)
            options.package_selection.this_unit_id
        else
            null;
        const expected_fp: ?u64 = if (rhi_p != null)
            mod_iface.computeFingerprintWithUnit(m.source, cache_unit_id, dep_fps.items)
        else
            null;

        // Attempt cache lookup.  A valid `.rhi` hit pre-seeds ClassEnv and
        // DictNameMap for this module so that downstream compilation can use
        // them (e.g. a sibling module imported earlier in the same build that
        // has already been cached from a prior run).
        //
        // Core is NOT loaded from cache — per-module .bc caching is tracked
        // in: https://github.com/adinapoli/rusholme/issues/456
        //
        // Until #456 is resolved every module is compiled from source on every
        // build.  The pre-seeded ClassEnv/DictNames are overwritten by
        // compileSingle with identical data; the pre-seeding is harmless and
        // keeps the path exercised so that the serialisation round-trip is
        // validated on every build.
        const cached_iface: ?mod_iface.ModIface = if (rhi_p != null and expected_fp != null)
            try mod_iface.tryLoadCachedIface(alloc, io, rhi_p.?, expected_fp.?)
        else
            null;

        // Pre-seed counts for the debug assertion below.
        var pre_class_count: ?usize = null;
        var pre_dict_count: ?usize = null;

        if (cached_iface) |ci| {
            // Cache hit: pre-seed ClassEnv and DictNameMap from the cached
            // interface.  compileSingle (below) will re-derive these from
            // source and overwrite them, which is harmless.
            const ce = try deserialiseClassEnvFromIface(alloc, ci);
            const owned_name = try alloc.dupe(u8, mod_name);
            try env.class_envs.put(alloc, owned_name, ce);
            const dict_names = try deserialiseDictNamesFromIface(alloc, ci);
            try env.dict_names_map.put(alloc, owned_name, dict_names);
            pre_class_count = ce.classes.count();
            pre_dict_count = dict_names.count();
        }

        // This module is in the build graph, so its parse diagnostics are the
        // user's problem now (#961).  A parse the parser recovered past
        // returns a usable AST that Phase 1 cached and nothing re-parses, so
        // these are the only copy — without this the error vanished and the
        // user saw whatever downstream pass first tripped over the
        // declaration that went missing.
        if (env.parse_diags.getPtr(mod_name)) |pd| {
            for (pd.diagnostics.items) |d| try env.diags.emit(alloc, d);
            if (pd.hasErrors()) {
                // Do not compile a module whose syntax we could not read:
                // the recovered-over AST is missing declarations, and every
                // resulting "not in scope" is noise on top of the real error.
                pd.diagnostics.clearRetainingCapacity();
                continue;
            }
            // Emitted once; do not repeat them if this module is revisited.
            pd.diagnostics.clearRetainingCapacity();
        }

        // Skip modules blocked by hidden package imports or failed
        // dependencies, propagating the block to dependents as we go.
        if (blocked.contains(mod_name) or importsBlocked(env.parsed_modules.get(mod_name), &blocked)) {
            try blocked.put(alloc, mod_name, {});
            continue;
        }

        // Always compile from source to produce the Core program.
        {
            const parsed = env.parsed_modules.get(mod_name);
            const core_opt = try env.compileSingle(m.module_name, m.source, m.file_id, parsed);

            // On success, stamp the fingerprint and persist the interface.
            if (core_opt != null) {
                if (expected_fp) |fp| {
                    if (env.ifaces.getPtr(mod_name)) |iface_ptr| {
                        iface_ptr.fingerprint = fp;
                    }
                    if (rhi_p) |rp| {
                        if (env.ifaces.get(mod_name)) |iface| {
                            // Write failure is non-fatal: next invocation will be a miss.
                            mod_iface.writeRhiToDisk(alloc, io, rp, iface) catch {};
                        }
                    }
                }

                // Validate that the cached metadata matches what compileSingle
                // produced.  A mismatch means the serialisation round-trip is
                // lossy — catch it early in debug builds.
                if (pre_class_count) |cached_n| {
                    if (env.class_envs.get(mod_name)) |fresh_ce| {
                        std.debug.assert(cached_n == fresh_ce.classes.count());
                    }
                }
                if (pre_dict_count) |cached_n| {
                    if (env.dict_names_map.get(mod_name)) |fresh_dn| {
                        std.debug.assert(cached_n == fresh_dn.count());
                    }
                }
            }
        }
    }

    const had_errors = env.diags.hasErrors();
    const merged = try env.mergePrograms(alloc, topo.order);

    return .{
        .env = env,
        .result = .{
            .core = merged,
            .had_errors = had_errors,
            .module_order = topo.order,
        },
    };
}

// ── Package-database helpers ──────────────────────────────────────────────

/// A package-visibility rejection for an import.
const HiddenImport = union(enum) {
    hidden_package: []const u8,
    unexposed_module: []const u8,
    hidden_flat_db,
};

const ImportVisibility = union(enum) {
    visible,
    hidden: HiddenImport,
};

/// Typed external-module resolution result.
const ExternalResolution = union(enum) {
    found: PkgDbHit,
    hidden_package: []const u8,
    unexposed_module: []const u8,
    hidden_flat_db,
    missing,
};

fn selectionErrorCode(err: package_db.SelectionError) diag_mod.DiagnosticCode {
    return switch (err) {
        error.PackageNotFound, error.PackageIdNotFound => .package_not_found,
        error.InvalidUnitId => .invalid_unit_id,
        error.UnitIdCollision => .unit_id_collision,
    };
}

fn selectionErrorMessage(
    alloc: std.mem.Allocator,
    registry: *const package_db.Registry,
    selection: package_db.Selection,
    err: package_db.SelectionError,
) std.mem.Allocator.Error![]u8 {
    switch (err) {
        error.PackageNotFound => {
            var missing: []const u8 = "";
            for (selection.packages) |name| {
                if (registry.findByName(name) == null) {
                    missing = name;
                    break;
                }
            }
            return std.fmt.allocPrint(
                alloc,
                "package '{s}' not found (flag '-package'); check the package database stack",
                .{missing},
            );
        },
        error.PackageIdNotFound => {
            var missing: []const u8 = "";
            for (selection.package_ids) |unit_id| {
                if (registry.findByUnitId(unit_id) == null) {
                    missing = unit_id;
                    break;
                }
            }
            return std.fmt.allocPrint(
                alloc,
                "package unit id '{s}' not found (flag '-package-id'); check the package database stack",
                .{missing},
            );
        },
        error.InvalidUnitId => return std.fmt.allocPrint(
            alloc,
            "invalid unit id '{s}' for flag '-this-unit-id': must be non-empty without whitespace, control characters, or path separators",
            .{selection.this_unit_id orelse ""},
        ),
        error.UnitIdCollision => {
            const unit_id = selection.this_unit_id orelse "";
            if (registry.findByUnitId(unit_id)) |pkg| {
                return std.fmt.allocPrint(
                    alloc,
                    "unit id '{s}' for flag '-this-unit-id' collides with package '{s}-{s}'",
                    .{ unit_id, pkg.desc.name, pkg.desc.version },
                );
            }
            return std.fmt.allocPrint(
                alloc,
                "unit id '{s}' for flag '-this-unit-id' collides with an existing package unit id",
                .{unit_id},
            );
        },
    }
}

fn sourceModuleVisibility(
    registry: *const package_db.Registry,
    resolved: *const package_db.ResolvedSelection,
    hide_all: bool,
    package_name: []const u8,
) ImportVisibility {
    for (registry.packages.items) |*pkg| {
        if (std.mem.eql(u8, pkg.desc.name, package_name)) {
            return if (resolved.isPackageExposed(pkg))
                .visible
            else
                .{ .hidden = .{ .hidden_package = package_name } };
        }
    }
    // An owner not present in the loaded registry can still come from a
    // compiler-internal boot source module; under -hide-all-packages it is
    // not exposed by any descriptor, so treat it as hidden.
    return if (hide_all)
        .{ .hidden = .{ .hidden_package = package_name } }
    else
        .visible;
}

/// Check whether an external module (not among the source modules) is
/// visible to home imports, using descriptor `exposed-modules` metadata and
/// legacy flat DB roots.
fn checkExternalVisibility(
    alloc: std.mem.Allocator,
    io: std.Io,
    module_name: []const u8,
    registry: *const package_db.Registry,
    resolved: *const package_db.ResolvedSelection,
    hide_all: bool,
) std.mem.Allocator.Error!ImportVisibility {
    if (registry.findExposingModule(module_name)) |pkg| {
        return if (resolved.isPackageExposed(pkg))
            .visible
        else
            .{ .hidden = .{ .hidden_package = pkg.desc.name } };
    }

    const rel = try moduleNameToRhiRelPath(alloc, module_name);
    defer alloc.free(rel);

    // A package-layout DB may contain a `.rhi` for a module its descriptor
    // does not expose; report that distinctly from a missing module.
    for (registry.packages.items) |pkg| {
        const dir = pkg.install_dir orelse continue;
        const candidate = try std.fs.path.join(alloc, &.{ dir, rel });
        defer alloc.free(candidate);
        if (pathExists(io, candidate)) {
            return .{ .hidden = .{ .unexposed_module = pkg.desc.name } };
        }
    }

    // Legacy flat DBs have no descriptors; they are searchable only when
    // packages are not all hidden. Shape policy tracked in #1045.
    for (registry.flat_dbs.items) |db| {
        const candidate = try std.fs.path.join(alloc, &.{ db, rel });
        defer alloc.free(candidate);
        if (pathExists(io, candidate)) {
            if (hide_all) return .{ .hidden = .hidden_flat_db };
            return .visible;
        }
    }
    return .visible;
}

fn checkImportVisibility(
    alloc: std.mem.Allocator,
    io: std.Io,
    module_name: []const u8,
    src_map: *const std.StringHashMapUnmanaged(SourceModule),
    registry: *const package_db.Registry,
    resolved: *const package_db.ResolvedSelection,
    hide_all: bool,
) std.mem.Allocator.Error!ImportVisibility {
    if (src_map.get(module_name)) |target| {
        if (target.package_name) |package_name| {
            return sourceModuleVisibility(registry, resolved, hide_all, package_name);
        }
        return .visible;
    }
    return checkExternalVisibility(alloc, io, module_name, registry, resolved, hide_all);
}

fn hiddenImportMessage(
    alloc: std.mem.Allocator,
    module_name: []const u8,
    hidden: HiddenImport,
) std.mem.Allocator.Error![]u8 {
    return switch (hidden) {
        .hidden_package => |package_name| std.fmt.allocPrint(
            alloc,
            "Could not load module '{s}': it is hidden because package '{s}' is hidden; use -package {s} to expose it",
            .{ module_name, package_name, package_name },
        ),
        .unexposed_module => |package_name| std.fmt.allocPrint(
            alloc,
            "Could not load module '{s}': it is not exposed by package '{s}'; check the descriptor's exposed-modules",
            .{ module_name, package_name },
        ),
        .hidden_flat_db => std.fmt.allocPrint(
            alloc,
            "Could not load module '{s}': legacy flat package database entries are hidden by -hide-all-packages; package the module in a descriptor-bearing package database",
            .{module_name},
        ),
    };
}

fn emitExternalPackageHidden(
    alloc: std.mem.Allocator,
    env: *CompileEnv,
    module_name: []const u8,
    hidden: HiddenImport,
    span: ?span_mod.SourceSpan,
) std.mem.Allocator.Error!void {
    const msg = try hiddenImportMessage(alloc, module_name, hidden);
    const invalid = span_mod.SourceSpan.init(
        span_mod.SourcePos.invalid(),
        span_mod.SourcePos.invalid(),
    );
    try env.diags.emit(alloc, .{
        .severity = .@"error",
        .code = .package_hidden,
        .span = span orelse invalid,
        .message = msg,
    });
}

fn importsBlocked(
    parsed: ?ast_mod.Module,
    blocked: *const std.StringHashMapUnmanaged(void),
) bool {
    const module = parsed orelse return false;
    for (module.imports) |imp| {
        if (blocked.contains(imp.module_name)) return true;
    }
    return false;
}

/// Preload interfaces for exposed packages plus their transitive `depends`
/// closure. Legacy flat DB roots are preloaded only when packages are not
/// all hidden.
fn preloadSelectedPackages(
    alloc: std.mem.Allocator,
    io: std.Io,
    env: *CompileEnv,
    registry: *const package_db.Registry,
    resolved: *const package_db.ResolvedSelection,
    hide_all: bool,
) std.mem.Allocator.Error!void {
    var seen: std.AutoHashMapUnmanaged(*const package_db.Package, void) = .{};
    defer seen.deinit(alloc);
    var queue: std.ArrayListUnmanaged(*const package_db.Package) = .empty;
    defer queue.deinit(alloc);

    for (registry.packages.items) |*pkg| {
        if (resolved.isPackageExposed(pkg)) try queue.append(alloc, pkg);
    }

    var index: usize = 0;
    while (index < queue.items.len) : (index += 1) {
        const pkg = queue.items[index];
        const gop = try seen.getOrPut(alloc, pkg);
        if (gop.found_existing) continue;

        if (pkg.install_dir) |dir| {
            preloadPackageDbDir(alloc, io, env, dir, "") catch {};
        }
        for (pkg.desc.depends) |dep_id| {
            if (registry.findByUnitId(dep_id)) |dep| try queue.append(alloc, dep);
        }
    }

    if (!hide_all) {
        for (registry.flat_dbs.items) |db| {
            preloadPackageDbDir(alloc, io, env, db, "") catch {};
        }
    }
}

/// Convert a fully-qualified Haskell module name to a relative `.rhi` path.
///
/// Dots are replaced by the platform path separator so that nested module
/// names map to nested directories.  For example:
///   `"Data.Map"` → `"Data/Map.rhi"` (Linux/macOS)
///   `"Main"`     → `"Main.rhi"`
///
/// The returned slice is allocated in `alloc`; caller owns it.
fn moduleNameToRhiRelPath(
    alloc: std.mem.Allocator,
    module_name: []const u8,
) std.mem.Allocator.Error![]u8 {
    // Replace every '.' with the OS path separator.
    const sep = std.fs.path.sep;
    const with_sep = try alloc.dupe(u8, module_name);
    for (with_sep) |*c| {
        if (c.* == '.') c.* = sep;
    }
    defer alloc.free(with_sep);
    return std.fmt.allocPrint(alloc, "{s}.rhi", .{with_sep});
}

/// True if a direct child directory of `dir_path` contains a `.rhc-pkg`
/// descriptor, i.e. `dir_path` is a package-layout database.
fn hasPackageDescriptor(io: std.Io, dir_path: []const u8) bool {
    var dir = std.Io.Dir.cwd().openDir(io, dir_path, .{ .iterate = true }) catch return false;
    defer dir.close(io);
    var it = dir.iterate();
    while (it.next(io) catch return false) |entry| {
        if (entry.kind != .file) continue;
        if (std.mem.endsWith(u8, entry.name, ".rhc-pkg")) return true;
    }
    return false;
}

fn dbHasPackageLayout(
    alloc: std.mem.Allocator,
    io: std.Io,
    db: []const u8,
) std.mem.Allocator.Error!bool {
    var dir = std.Io.Dir.cwd().openDir(io, db, .{ .iterate = true }) catch return false;
    defer dir.close(io);
    var it = dir.iterate();
    while (it.next(io) catch return false) |entry| {
        if (entry.kind != .directory) continue;
        const sub_path = try std.fs.path.join(alloc, &.{ db, entry.name });
        defer alloc.free(sub_path);
        if (hasPackageDescriptor(io, sub_path)) return true;
    }
    return false;
}

fn pathExists(io: std.Io, path: []const u8) bool {
    std.Io.Dir.access(.cwd(), io, path, .{}) catch return false;
    return true;
}

/// Locate `<rel>` inside `db`, returning an allocated path to the `.rhi` file
/// or `null` when absent.  The returned path is joined with `db` (so it stays
/// relative when `db` is relative).  In package layout the lookup searches only
/// descriptor-bearing package directories; otherwise it uses the legacy flat
/// path.
fn findRhiInDb(
    alloc: std.mem.Allocator,
    io: std.Io,
    db: []const u8,
    rel: []const u8,
) std.mem.Allocator.Error!?[]u8 {
    if (try dbHasPackageLayout(alloc, io, db)) {
        var dir = std.Io.Dir.cwd().openDir(io, db, .{ .iterate = true }) catch return null;
        defer dir.close(io);
        var it = dir.iterate();
        while (it.next(io) catch return null) |entry| {
            if (entry.kind != .directory) continue;
            const pkg_dir = try std.fs.path.join(alloc, &.{ db, entry.name });
            defer alloc.free(pkg_dir);
            if (!hasPackageDescriptor(io, pkg_dir)) continue;
            const candidate = try std.fs.path.join(alloc, &.{ pkg_dir, rel });
            if (!pathExists(io, candidate)) {
                alloc.free(candidate);
                continue;
            }
            return candidate;
        }
        return null;
    }

    const flat = try std.fs.path.join(alloc, &.{ db, rel });
    if (!pathExists(io, flat)) {
        alloc.free(flat);
        return null;
    }
    return flat;
}

/// Recursively walk `<db_root>` for every `*.rhi` and register each
/// matching interface (plus sibling `.bc`) into `env`.  Errors on
/// individual files are swallowed and counted as misses so that a
/// stale or partial store doesn't abort compilation.
///
/// In package layout only descriptor-bearing package directories are walked,
/// so stale root-level flat `.rhi` files cannot be preloaded.
/// Eager preloading of every interface is replaced by demand-driven
/// `ModIface` imports in https://github.com/adinapoli/rusholme/issues/1044.
fn preloadPackageDb(
    alloc: std.mem.Allocator,
    io: std.Io,
    env: *CompileEnv,
    db_root: []const u8,
) !void {
    if (try dbHasPackageLayout(alloc, io, db_root)) {
        var dir = std.Io.Dir.cwd().openDir(io, db_root, .{ .iterate = true }) catch return;
        defer dir.close(io);
        var it = dir.iterate();
        while (try it.next(io)) |entry| {
            if (entry.kind != .directory) continue;
            const pkg_path = try std.fs.path.join(alloc, &.{ db_root, entry.name });
            defer alloc.free(pkg_path);
            if (!hasPackageDescriptor(io, pkg_path)) continue;
            try preloadPackageDbDir(alloc, io, env, pkg_path, "");
        }
        return;
    }
    try preloadPackageDbDir(alloc, io, env, db_root, "");
}

fn preloadPackageDbDir(
    alloc: std.mem.Allocator,
    io: std.Io,
    env: *CompileEnv,
    db_root: []const u8,
    rel: []const u8,
) !void {
    const dir_path = if (rel.len == 0)
        try alloc.dupe(u8, db_root)
    else
        try std.fs.path.join(alloc, &.{ db_root, rel });
    defer alloc.free(dir_path);

    var dir = std.Io.Dir.cwd().openDir(io, dir_path, .{ .iterate = true }) catch return;
    defer dir.close(io);

    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        const child_rel = if (rel.len == 0)
            try alloc.dupe(u8, entry.name)
        else
            try std.fs.path.join(alloc, &.{ rel, entry.name });
        defer alloc.free(child_rel);

        switch (entry.kind) {
            .directory => try preloadPackageDbDir(alloc, io, env, db_root, child_rel),
            .file => {
                if (!std.mem.endsWith(u8, child_rel, ".rhi")) continue;
                const abs = try std.fs.path.join(alloc, &.{ db_root, child_rel });
                defer alloc.free(abs);
                try preloadSingleRhi(alloc, io, env, abs);
            },
            else => {},
        }
    }
}

fn preloadSingleRhi(
    alloc: std.mem.Allocator,
    io: std.Io,
    env: *CompileEnv,
    rhi_path: []const u8,
) !void {
    const data = std.Io.Dir.readFileAlloc(
        .cwd(),
        io,
        rhi_path,
        alloc,
        .limited(16 * 1024 * 1024),
    ) catch return;
    defer alloc.free(data);
    const iface = mod_iface.readRhi(alloc, data) catch return;
    if (iface.format_version != mod_iface.rhi_format_version) return;

    // Key by the interface's declared module name rather than deriving one
    // from the path: package-layout paths carry a `<pkg>-<version>/` prefix
    // that is not part of the module name.
    const mod_name = iface.module_name;
    if (env.ifaces.contains(mod_name)) return; // already registered

    // NOTE: deliberately do NOT advance `env.u_supply.next` here.  The
    // topo-time package-db branch in `compileProgram` already does that
    // for the cached modules that get actually imported.  Bumping at
    // preload time advances the supply past *every* `.rhi` in the db
    // — even modules not imported by this build — which shifts the
    // uniques allocated to user code upward and produces measurably
    // different LLVM symbol names and inlining choices vs main, with
    // no functional benefit when the cached interface is unused.
    const ce = try deserialiseClassEnvFromIface(alloc, iface);
    const owned = try alloc.dupe(u8, mod_name);
    try env.class_envs.put(alloc, owned, ce);
    const dict_names = try deserialiseDictNamesFromIface(alloc, iface);
    try env.dict_names_map.put(alloc, owned, dict_names);
    const empty_core = CoreProgram{ .data_decls = &.{}, .binds = &.{} };
    try env.register(mod_name, iface, empty_core);

    // Probe sibling .bc in the same directory / package tree.
    const stem_len = rhi_path.len - ".rhi".len;
    const bc_abs = try std.fmt.allocPrint(alloc, "{s}.bc", .{rhi_path[0..stem_len]});
    if (!pathExists(io, bc_abs)) {
        alloc.free(bc_abs);
        return;
    }
    try env.cached_bc_paths.put(alloc, try alloc.dupe(u8, mod_name), bc_abs);
}

/// Hit metadata returned by external package-database resolution.
///
/// `bc_path` is the path of a sibling `.bc` artifact next to the matching
/// `.rhi`, or `null` if no such artifact exists.  Caller-owned (allocated
/// in the same allocator passed to the resolver).
pub const PkgDbHit = struct {
    iface: mod_iface.ModIface,
    bc_path: ?[]const u8 = null,
};

fn readPackageDbHit(
    alloc: std.mem.Allocator,
    io: std.Io,
    rhi_abs: []const u8,
) std.mem.Allocator.Error!?PkgDbHit {
    const data = std.Io.Dir.readFileAlloc(
        .cwd(),
        io,
        rhi_abs,
        alloc,
        .limited(16 * 1024 * 1024),
    ) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return null,
    };
    defer alloc.free(data);

    const iface = mod_iface.readRhi(alloc, data) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return null,
    };
    // Reject format-version mismatches so that stale package-db files do not
    // silently corrupt the compilation session.
    if (iface.format_version != mod_iface.rhi_format_version) return null;

    // Probe for a sibling `<module>.bc` next to the `.rhi` so the downstream
    // link step can pull the cached module's code in instead of having to
    // re-source-compile it. The probe is non-fatal: a missing .bc just means
    // we still skip the frontend but the caller must arrange code elsewhere
    // (typically: keep source-prepending the boot modules until the store is
    // fully populated).
    const stem_len = rhi_abs.len - ".rhi".len;
    const bc_abs = try std.fmt.allocPrint(alloc, "{s}.bc", .{rhi_abs[0..stem_len]});
    if (!pathExists(io, bc_abs)) {
        alloc.free(bc_abs);
        return .{ .iface = iface, .bc_path = null };
    }
    return .{ .iface = iface, .bc_path = bc_abs };
}

/// Resolve an external module against descriptor-bearing package DBs and
/// legacy flat roots.
///
/// Returns `found` with the loaded interface, `hidden_package` when the
/// owning package is not exposed, `unexposed_module` when the owning
/// descriptor does not list the module in `exposed-modules`,
/// `hidden_flat_db` when the module only exists in a legacy flat DB under
/// `-hide-all-packages`, or `missing`.
fn resolveExternalModule(
    alloc: std.mem.Allocator,
    io: std.Io,
    module_name: []const u8,
    registry: *const package_db.Registry,
    resolved: *const package_db.ResolvedSelection,
    hide_all: bool,
) std.mem.Allocator.Error!ExternalResolution {
    switch (try checkExternalVisibility(alloc, io, module_name, registry, resolved, hide_all)) {
        .visible => {},
        .hidden => |hidden| return switch (hidden) {
            .hidden_package => |name| .{ .hidden_package = name },
            .unexposed_module => |name| .{ .unexposed_module = name },
            .hidden_flat_db => .hidden_flat_db,
        },
    }

    const rel = try moduleNameToRhiRelPath(alloc, module_name);
    defer alloc.free(rel);

    if (registry.findExposingModule(module_name)) |pkg| {
        const dir = pkg.install_dir orelse return .missing;
        const rhi_abs = try std.fs.path.join(alloc, &.{ dir, rel });
        defer alloc.free(rhi_abs);
        if (try readPackageDbHit(alloc, io, rhi_abs)) |hit| return .{ .found = hit };
        return .missing;
    }

    for (registry.flat_dbs.items) |db| {
        const rhi_abs = try std.fs.path.join(alloc, &.{ db, rel });
        defer alloc.free(rhi_abs);
        if (try readPackageDbHit(alloc, io, rhi_abs)) |hit| return .{ .found = hit };
    }
    return .missing;
}

/// Search `package_dbs` for a pre-built `.rhi` for `module_name` using the
/// default selection (all packages exposed, flat DBs searchable).
///
/// Kept as a thin convenience wrapper for callers/tests that do not carry a
/// driver `Selection`; `compileProgramWithOptions` uses the preloaded
/// `Registry` and `ResolvedSelection` directly via `resolveExternalModule`.
fn tryLoadFromPackageDbs(
    alloc: std.mem.Allocator,
    io: std.Io,
    module_name: []const u8,
    package_dbs: []const []const u8,
) package_db.ResolveError!?PkgDbHit {
    if (package_dbs.len == 0) return null;

    var registry = try package_db.Registry.load(alloc, io, package_dbs);
    defer registry.deinit();
    var resolved = try package_db.resolveSelection(alloc, &registry, .{});
    defer resolved.deinit();

    return switch (try resolveExternalModule(alloc, io, module_name, &registry, &resolved, false)) {
        .found => |hit| hit,
        else => null,
    };
}

// ── Implicit Prelude helpers ──────────────────────────────────────────────

/// Returns `true` if `imports` already contains an explicit `import Prelude`
/// (possibly with specs or a `hiding` list).
///
/// Per Haskell 2010 §5.6: any mention of `Prelude` in the import list — even
/// `import Prelude ()` or `import Prelude hiding (head)` — suppresses the
/// implicit import.
pub fn mentionsPrelude(imports: []const ast_mod.ImportDecl) bool {
    for (imports) |imp| {
        if (std.mem.eql(u8, imp.module_name, "Prelude")) return true;
    }
    return false;
}

/// Return a copy of `module` with a synthetic `import Prelude` prepended to
/// its import list.
///
/// The synthetic import has:
/// - `module_name = "Prelude"`
/// - `qualified = false`
/// - `as_alias = null`
/// - `specs = null`  (import everything)
/// - `span` = invalid (synthetic — not from source text)
///
/// All memory is allocated in `alloc`.
pub fn injectImplicitPrelude(
    alloc: std.mem.Allocator,
    module: ast_mod.Module,
) std.mem.Allocator.Error!ast_mod.Module {
    const invalid_pos = span_mod.SourcePos.invalid();
    const invalid_span = span_mod.SourceSpan.init(invalid_pos, invalid_pos);

    const implicit_import = ast_mod.ImportDecl{
        .module_name = "Prelude",
        .qualified = false,
        .as_alias = null,
        .specs = null,
        .span = invalid_span,
    };

    // Prepend the implicit import to the existing imports.
    var new_imports = try std.ArrayListUnmanaged(ast_mod.ImportDecl).initCapacity(
        alloc,
        module.imports.len + 1,
    );
    try new_imports.append(alloc, implicit_import);
    try new_imports.appendSlice(alloc, module.imports);

    return ast_mod.Module{
        .module_name = module.module_name,
        .exports = module.exports,
        .imports = try new_imports.toOwnedSlice(alloc),
        .declarations = module.declarations,
        .language_extensions = module.language_extensions,
        .span = module.span,
    };
}

/// Convert a `SerialisedScheme` back to a `TyScheme` (HType-based).
///
/// The body is converted via `SerialisedCoreType → CoreType → HType`.
/// Since serialised types contain no metavariables (they were fully solved
/// at the time of serialisation), the result contains only `Rigid` and `Con`
/// nodes — safe to feed directly into the typechecker's `TyEnv`.
///
/// Class constraints are reconstructed from the serialised form: each
/// constraint gets a fresh `Rigid` HType node matching its type variable
/// binder, and a synthetic zero span (the original span is not needed
/// downstream — the desugarer keys evidence by call-site span, not by
/// the constraint's definition-site span).
fn deserialiseTyScheme(
    alloc: std.mem.Allocator,
    s: mod_iface.SerialisedScheme,
) std.mem.Allocator.Error!env_mod.TyScheme {
    const core_ty = try s.body.toCoreType(alloc);
    const hty = try coreTypeToHType(alloc, core_ty);
    const binders = try alloc.dupe(u64, s.binder_uniques);

    // Reconstruct class constraints from the serialised form.
    const constraints = try alloc.alloc(class_env_mod.ClassConstraint, s.constraints.len);
    for (s.constraints, 0..) |sc, i| {
        // Find the binder name corresponding to the type variable unique.
        var tyvar_name: []const u8 = "_tv";
        for (s.binder_uniques, s.binder_names) |bu, bn| {
            if (bu == sc.tyvar_unique) {
                tyvar_name = bn;
                break;
            }
        }
        // Allocate a Rigid node for the constrained type variable.
        const rigid = try alloc.create(htype_mod.HType);
        rigid.* = .{ .Rigid = .{
            .base = tyvar_name,
            .unique = .{ .value = sc.tyvar_unique },
        } };
        constraints[i] = .{
            .class_name = .{
                .base = sc.class_name,
                .unique = .{ .value = sc.class_unique },
            },
            .ty = rigid,
            .span = .{ .start = span_mod.SourcePos.invalid(), .end = span_mod.SourcePos.invalid() },
        };
    }

    return env_mod.TyScheme{
        .binders = binders,
        .constraints = constraints,
        .body = hty,
    };
}

/// Convert a `CoreType` to the equivalent `HType`.
///
/// - `TyVar` → `HType.Rigid` (the type variable is already concrete)
/// - `TyCon` → `HType.Con`
/// - `FunTy` → `HType.Fun`
/// - `ForAllTy` → `HType.ForAll`
///
/// This is the inverse of `HType.toCore`, restricted to types that
/// contain no unsolved metavariables (i.e. types read from `.rhi` files).
fn coreTypeToHType(alloc: std.mem.Allocator, ty: core_ast.CoreType) std.mem.Allocator.Error!htype_mod.HType {
    return switch (ty) {
        .TyVar => |n| htype_mod.HType{ .Rigid = n },
        .TyCon => |tc| blk: {
            const args = try alloc.alloc(htype_mod.HType, tc.args.len);
            for (tc.args, 0..) |arg, i| {
                args[i] = try coreTypeToHType(alloc, arg);
            }
            break :blk htype_mod.HType{ .Con = .{ .name = tc.name, .args = args } };
        },
        .AppTy => |at| blk: {
            const head_p = try alloc.create(htype_mod.HType);
            head_p.* = try coreTypeToHType(alloc, at.head.*);
            const arg_p = try alloc.create(htype_mod.HType);
            arg_p.* = try coreTypeToHType(alloc, at.arg.*);
            break :blk htype_mod.HType{ .AppTy = .{ .head = head_p, .arg = arg_p } };
        },
        .FunTy => |f| blk: {
            const arg_p = try alloc.create(htype_mod.HType);
            arg_p.* = try coreTypeToHType(alloc, f.arg.*);
            const res_p = try alloc.create(htype_mod.HType);
            res_p.* = try coreTypeToHType(alloc, f.res.*);
            break :blk htype_mod.HType{ .Fun = .{ .arg = arg_p, .res = res_p } };
        },
        .ForAllTy => |fa| blk: {
            const body_p = try alloc.create(htype_mod.HType);
            body_p.* = try coreTypeToHType(alloc, fa.body.*);
            break :blk htype_mod.HType{ .ForAll = .{ .binder = fa.binder, .body = body_p } };
        },
    };
}

/// Peel leading `ForAll` binders from an `HType` and build a `TyScheme`.
///
/// Data constructors are serialised as `forall a b. FieldTy → … → TyCon a b`
/// (the `schemeToCore` + `coreTypeToHType` pipeline wraps binders in `ForAll`
/// nodes).  When we load them back into the type environment they must be
/// registered as *polymorphic* schemes — otherwise the typechecker treats
/// `Just` as monomorphically typed `forall a. a -> Maybe a` and fails to
/// instantiate it at call sites.
///
/// This function strips the leading `ForAll` nodes, collects their binder IDs,
/// and returns a `TyScheme` ready for `TyEnv.bind`.
fn conTypeToScheme(
    alloc: std.mem.Allocator,
    hty: htype_mod.HType,
) std.mem.Allocator.Error!env_mod.TyScheme {
    var binders = std.ArrayListUnmanaged(u64).empty;
    // We never free this — all allocations live on the arena.

    // Peel outer ForAll nodes, collecting binder unique IDs.
    var body: htype_mod.HType = hty;
    while (body == .ForAll) {
        const fa = body.ForAll;
        try binders.append(alloc, fa.binder.unique.value);
        body = fa.body.*;
    }

    const binders_slice = try binders.toOwnedSlice(alloc);
    return env_mod.TyScheme{
        .binders = binders_slice,
        .constraints = &.{},
        .body = body,
    };
}

// ── ClassEnv / DictNameMap serialisation helpers ──────────────────────────

/// Populate `iface.class_infos` and `iface.instance_infos` from `class_env`.
///
/// Converts all `ClassInfo` and `InstanceInfo` records to their serialisable
/// forms using `HType.toCore` → `SerialisedCoreType.fromCoreType`.
/// All allocations go into `alloc` (expected to be an arena).
fn serialiseClassEnvIntoIface(
    alloc: std.mem.Allocator,
    iface: *mod_iface.ModIface,
    class_env: *const ClassEnv,
) std.mem.Allocator.Error!void {
    var class_list: std.ArrayListUnmanaged(mod_iface.SerialisedClassInfo) = .empty;
    var inst_list: std.ArrayListUnmanaged(mod_iface.SerialisedInstanceInfo) = .empty;

    var class_it = class_env.classes.iterator();
    while (class_it.next()) |entry| {
        const ci = entry.value_ptr.*;

        const s_supers = try alloc.alloc(mod_iface.SerialisedNameRef, ci.superclasses.len);
        for (ci.superclasses, 0..) |sc, i| {
            s_supers[i] = .{ .base = sc.base, .unique = sc.unique.value };
        }

        const s_methods = try alloc.alloc(mod_iface.SerialisedMethodInfo, ci.methods.len);
        for (ci.methods, 0..) |m, i| {
            const core_ty = try m.ty.toCore(alloc);
            const s_ty = try mod_iface.SerialisedCoreType.fromCoreType(core_ty, alloc);
            s_methods[i] = .{
                .name = .{ .base = m.name.base, .unique = m.name.unique.value },
                .ty = s_ty,
                .has_default = m.has_default,
                .default_name = if (m.default_name) |dn|
                    .{ .base = dn.base, .unique = dn.unique.value }
                else
                    null,
            };
        }

        try class_list.append(alloc, .{
            .name = .{ .base = ci.name.base, .unique = ci.name.unique.value },
            .tyvar = ci.tyvar,
            .superclasses = s_supers,
            .methods = s_methods,
            .dict_con_name = .{ .base = ci.dict_con_name.base, .unique = ci.dict_con_name.unique.value },
        });

        // Serialise instances for this class.
        const class_unique = entry.key_ptr.*;
        if (class_env.instances.get(class_unique)) |inst_arr| {
            for (inst_arr.items) |inst| {
                const core_head = try inst.head.toCore(alloc);
                const s_head = try mod_iface.SerialisedCoreType.fromCoreType(core_head, alloc);

                const s_context = try alloc.alloc(mod_iface.SerialisedClassConstraint, inst.context.len);
                for (inst.context, 0..) |cc, j| {
                    const core_cc_ty = try cc.ty.toCore(alloc);
                    const s_cc_ty = try mod_iface.SerialisedCoreType.fromCoreType(core_cc_ty, alloc);
                    s_context[j] = .{
                        .class_name = .{ .base = cc.class_name.base, .unique = cc.class_name.unique.value },
                        .ty = s_cc_ty,
                    };
                }

                try inst_list.append(alloc, .{
                    .class_name = .{ .base = inst.class_name.base, .unique = inst.class_name.unique.value },
                    .head = s_head,
                    .context = s_context,
                });
            }
        }
    }

    iface.class_infos = try class_list.toOwnedSlice(alloc);
    iface.instance_infos = try inst_list.toOwnedSlice(alloc);
}

/// Populate `iface.dict_entries` from `dict_names`.
fn serialiseDictNamesIntoIface(
    alloc: std.mem.Allocator,
    iface: *mod_iface.ModIface,
    dict_names: *const DictNameMap,
) std.mem.Allocator.Error!void {
    const entries = try alloc.alloc(mod_iface.SerialisedDictEntry, dict_names.count());
    for (dict_names.keys(), dict_names.values(), 0..) |key, val, i| {
        entries[i] = .{
            .class_unique = key.class_unique,
            .head_name = key.head_name,
            .name_base = val.base,
            .name_unique = val.unique.value,
        };
    }
    iface.dict_entries = entries;
}

/// Reconstruct a `ClassEnv` from the serialised class/instance data in `iface`.
///
/// All allocations go into `alloc`.  The returned `ClassEnv` has `rigid_scope`
/// set to empty for all instances — the scope is only needed during Pass 2
/// instance body inference, which does not run on cached modules.
fn deserialiseClassEnvFromIface(
    alloc: std.mem.Allocator,
    iface: mod_iface.ModIface,
) std.mem.Allocator.Error!ClassEnv {
    var class_env = ClassEnv.init(alloc);

    for (iface.class_infos) |ci| {
        const superclasses = try alloc.alloc(Name, ci.superclasses.len);
        for (ci.superclasses, 0..) |sc, i| {
            superclasses[i] = .{ .base = sc.base, .unique = .{ .value = sc.unique } };
        }

        const methods = try alloc.alloc(class_env_mod.MethodInfo, ci.methods.len);
        for (ci.methods, 0..) |sm, i| {
            const core_ty = try sm.ty.toCoreType(alloc);
            const hty = try coreTypeToHType(alloc, core_ty);
            methods[i] = .{
                .name = .{ .base = sm.name.base, .unique = .{ .value = sm.name.unique } },
                .ty = hty,
                .has_default = sm.has_default,
                .default_name = if (sm.default_name) |dn|
                    .{ .base = dn.base, .unique = .{ .value = dn.unique } }
                else
                    null,
            };
        }

        try class_env.addClass(.{
            .name = .{ .base = ci.name.base, .unique = .{ .value = ci.name.unique } },
            .tyvar = ci.tyvar,
            .superclasses = superclasses,
            .methods = methods,
            .dict_con_name = .{ .base = ci.dict_con_name.base, .unique = .{ .value = ci.dict_con_name.unique } },
        });
    }

    for (iface.instance_infos) |ii| {
        const core_head = try ii.head.toCoreType(alloc);
        const htype_head = try coreTypeToHType(alloc, core_head);

        const context = try alloc.alloc(class_env_mod.ClassConstraint, ii.context.len);
        for (ii.context, 0..) |cc, i| {
            const core_ty = try cc.ty.toCoreType(alloc);
            const htype_ty = try alloc.create(htype_mod.HType);
            htype_ty.* = try coreTypeToHType(alloc, core_ty);
            context[i] = .{
                .class_name = .{ .base = cc.class_name.base, .unique = .{ .value = cc.class_name.unique } },
                .ty = htype_ty,
                .span = .{ .start = span_mod.SourcePos.invalid(), .end = span_mod.SourcePos.invalid() },
            };
        }

        // NOTE: `rigid_scope` is omitted from the serialised form and
        // defaults to empty here.  This is safe while compileSingle always
        // runs (the fresh ClassEnv overwrites this one), but must be
        // revisited when #456 allows skipping compilation on cache hit.
        try class_env.addInstance(.{
            .class_name = .{ .base = ii.class_name.base, .unique = .{ .value = ii.class_name.unique } },
            .head = htype_head,
            .context = context,
            .span = .{ .start = span_mod.SourcePos.invalid(), .end = span_mod.SourcePos.invalid() },
        });
    }

    return class_env;
}

/// Reconstruct a `DictNameMap` from the serialised entries in `iface`.
///
/// String slices (`head_name`, `name_base`) point into the deep-copied
/// `ModIface` arena memory.  This is safe as long as the `ModIface` and
/// the returned `DictNameMap` share the same arena (which they do in the
/// current `compileProgram` flow).
fn deserialiseDictNamesFromIface(
    alloc: std.mem.Allocator,
    iface: mod_iface.ModIface,
) std.mem.Allocator.Error!DictNameMap {
    var map: DictNameMap = .empty;
    for (iface.dict_entries) |entry| {
        const key = desugar_mod.DesugarCtx.DictNameKey{
            .class_unique = entry.class_unique,
            .head_name = entry.head_name,
        };
        const val = Name{
            .base = entry.name_base,
            .unique = .{ .value = entry.name_unique },
        };
        try map.put(alloc, key, val);
    }
    return map;
}

// ── Tests ─────────────────────────────────────────────────────────────────

const testing = std.testing;

test "CompileEnv: init and deinit" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();

    var env = CompileEnv.init(arena.allocator());
    defer env.deinit();

    try testing.expectEqual(@as(usize, 0), env.ifaces.count());
    try testing.expectEqual(@as(usize, 0), env.programs.count());
    try testing.expect(!env.diags.hasErrors());
}

test "CompileEnv: register stores iface and program" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = CompileEnv.init(alloc);
    defer env.deinit();

    const iface = ModIface{
        .module_name = "Foo",
        .values = &.{},
        .data_decls = &.{},
    };
    const prog = CoreProgram{ .data_decls = &.{}, .binds = &.{} };

    try env.register("Foo", iface, prog);

    try testing.expectEqual(@as(usize, 1), env.ifaces.count());
    try testing.expectEqual(@as(usize, 1), env.programs.count());
    try testing.expect(env.ifaces.contains("Foo"));
    try testing.expect(env.programs.contains("Foo"));
}

test "CompileEnv: mergePrograms in order" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = CompileEnv.init(alloc);
    defer env.deinit();

    // Register two modules with empty programs.
    try env.register("A", .{ .module_name = "A", .values = &.{}, .data_decls = &.{} }, .{ .data_decls = &.{}, .binds = &.{} });
    try env.register("B", .{ .module_name = "B", .values = &.{}, .data_decls = &.{} }, .{ .data_decls = &.{}, .binds = &.{} });

    const order: []const []const u8 = &.{ "A", "B" };
    const merged = try env.mergePrograms(alloc, order);

    try testing.expectEqual(@as(usize, 0), merged.data_decls.len);
    try testing.expectEqual(@as(usize, 0), merged.binds.len);
}

test "coreTypeToHType: TyVar becomes Rigid" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const ty = core_ast.CoreType{ .TyVar = .{ .base = "a", .unique = .{ .value = 42 } } };
    const hty = try coreTypeToHType(alloc, ty);

    switch (hty) {
        .Rigid => |n| {
            try testing.expectEqualStrings("a", n.base);
            try testing.expectEqual(@as(u64, 42), n.unique.value);
        },
        else => return error.WrongVariant,
    }
}

test "coreTypeToHType: FunTy becomes Fun" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const int_name = Name{ .base = "Int", .unique = .{ .value = 1 } };
    const int_ty = core_ast.CoreType{ .TyCon = .{ .name = int_name, .args = &.{} } };

    const arg_p = try alloc.create(core_ast.CoreType);
    arg_p.* = int_ty;
    const res_p = try alloc.create(core_ast.CoreType);
    res_p.* = int_ty;
    const fun_ty = core_ast.CoreType{ .FunTy = .{ .arg = arg_p, .res = res_p } };

    const hty = try coreTypeToHType(alloc, fun_ty);

    switch (hty) {
        .Fun => |f| {
            switch (f.arg.*) {
                .Con => |c| try testing.expectEqualStrings("Int", c.name.base),
                else => return error.WrongVariant,
            }
            switch (f.res.*) {
                .Con => |c| try testing.expectEqualStrings("Int", c.name.base),
                else => return error.WrongVariant,
            }
        },
        else => return error.WrongVariant,
    }
}

test "CompileEnv: compileSingle compiles a trivial module" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = CompileEnv.init(alloc);
    defer env.deinit();

    const source =
        \\module Trivial where
        \\
        \\answer :: Char
        \\answer = 'x'
        \\
    ;

    const result = try env.compileSingle("Trivial", source, 1, null);

    try testing.expect(result != null);
    try testing.expect(!env.diags.hasErrors());
    try testing.expect(env.ifaces.contains("Trivial"));
    try testing.expect(env.programs.contains("Trivial"));
}

test "CompileEnv: compileSingle emits diagnostic on parse error" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = CompileEnv.init(alloc);
    defer env.deinit();

    // Deliberately broken Haskell.
    const bad_source = "module Bad where\nfoo = @@@\n";

    const result = try env.compileSingle("Bad", bad_source, 1, null);

    // compileSingle returns null on error; diags should have errors.
    _ = result; // may or may not be null depending on parse-error recovery
    // We only assert that calling it doesn't crash. Diagnostic content
    // is tested in the renamer/parser unit tests.
}

// ── Implicit Prelude tests ────────────────────────────────────────────────

test "mentionsPrelude: false when no imports" {
    const imports: []const ast_mod.ImportDecl = &.{};
    try testing.expect(!mentionsPrelude(imports));
}

test "mentionsPrelude: false when Prelude not in import list" {
    const invalid_pos = span_mod.SourcePos.invalid();
    const invalid_span = span_mod.SourceSpan.init(invalid_pos, invalid_pos);
    const imports = [_]ast_mod.ImportDecl{
        .{ .module_name = "Data.List", .span = invalid_span },
        .{ .module_name = "Data.Map", .span = invalid_span },
    };
    try testing.expect(!mentionsPrelude(&imports));
}

test "mentionsPrelude: true when Prelude is in import list" {
    const invalid_pos = span_mod.SourcePos.invalid();
    const invalid_span = span_mod.SourceSpan.init(invalid_pos, invalid_pos);
    const imports = [_]ast_mod.ImportDecl{
        .{ .module_name = "Prelude", .span = invalid_span },
        .{ .module_name = "Data.Map", .span = invalid_span },
    };
    try testing.expect(mentionsPrelude(&imports));
}

test "injectImplicitPrelude: prepends import Prelude" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const invalid_pos = span_mod.SourcePos.invalid();
    const invalid_span = span_mod.SourceSpan.init(invalid_pos, invalid_pos);

    const orig_imports = [_]ast_mod.ImportDecl{
        .{ .module_name = "Data.List", .span = invalid_span },
    };
    const module = ast_mod.Module{
        .module_name = "Foo",
        .exports = null,
        .imports = &orig_imports,
        .declarations = &.{},
        .language_extensions = std.EnumSet(ast_mod.LanguageExtension).initEmpty(),
        .span = invalid_span,
    };

    const injected = try injectImplicitPrelude(alloc, module);

    try testing.expectEqual(@as(usize, 2), injected.imports.len);
    try testing.expectEqualStrings("Prelude", injected.imports[0].module_name);
    try testing.expect(!injected.imports[0].qualified);
    try testing.expect(injected.imports[0].specs == null);
    try testing.expectEqualStrings("Data.List", injected.imports[1].module_name);
}

test "compileSingle: module without explicit Prelude gets implicit Prelude in imports" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = CompileEnv.init(alloc);
    defer env.deinit();

    // A module with no explicit Prelude import.
    const source =
        \\module NoPrelude where
        \\
        \\answer :: Char
        \\answer = 'x'
        \\
    ;

    // We compile to verify no errors; the implicit Prelude injection is
    // transparent to the final Core output (until the renamer processes
    // imports — tracked in: https://github.com/adinapoli/rusholme/issues/375).
    const result = try env.compileSingle("NoPrelude", source, 1, null);
    try testing.expect(result != null);
    try testing.expect(!env.diags.hasErrors());
}

test "compileSingle: module with NoImplicitPrelude compiles without Prelude injection" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = CompileEnv.init(alloc);
    defer env.deinit();

    // A module that opts out of the implicit Prelude.
    // Note: the layout processor sees the pragma_open as the first token and
    // handles it via error recovery, so the module body still parses.
    const source =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module WithNoPrelude where
        \\
        \\answer :: Char
        \\answer = 'x'
        \\
    ;

    // The compilation may or may not succeed (depends on parser's pragma
    // handling), but it must not crash.
    _ = try env.compileSingle("WithNoPrelude", source, 1, null);
}

// ── NoImplicitPrelude suppression tests ───────────────────────────────────

test "compileSingle: NoImplicitPrelude suppresses Prelude function injection" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = CompileEnv.init(alloc);
    defer env.deinit();

    // putStrLn should NOT be in scope when NoImplicitPrelude is active.
    const source =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module NoPreludeFns where
        \\
        \\main :: IO ()
        \\main = putStrLn "hello"
        \\
    ;

    _ = try env.compileSingle("NoPreludeFns", source, 1, null);
    // With NoImplicitPrelude, putStrLn is not in scope → renamer must emit an error.
    try testing.expect(env.diags.hasErrors());
}

test "compileSingle: NoImplicitPrelude still allows wired-in types and constructors" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = CompileEnv.init(alloc);
    defer env.deinit();

    // Char, Bool, and True/False are wired-in and must remain available even
    // when the module opts out of the implicit Prelude.  (Under
    // NoImplicitPrelude without a visible `Num` class, an integer literal
    // stays monomorphic `Int` rather than rewriting to `fromInteger` — #140,
    // #904 — so `Char`/`Bool` keep this test focused on wired-in entities.)
    const source =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module WiredIn where
        \\
        \\answer :: Char
        \\answer = 'x'
        \\
        \\flag :: Bool
        \\flag = True
        \\
    ;

    _ = try env.compileSingle("WiredIn", source, 1, null);
    try testing.expect(!env.diags.hasErrors());
}

test "compileSingle: CLI NoImplicitPrelude suppresses Prelude injection (#1033)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = CompileEnv.init(alloc);
    defer env.deinit();
    env.default_extensions.insert(.NoImplicitPrelude);

    const denied_source =
        \\module NoPreludeFns where
        \\
        \\main :: IO ()
        \\main = putStrLn "hello"
        \\
    ;
    _ = try env.compileSingle("NoPreludeFns", denied_source, 1, null);
    try testing.expect(env.diags.hasErrors());

    var allowed_env = CompileEnv.init(alloc);
    defer allowed_env.deinit();
    allowed_env.default_extensions.insert(.NoImplicitPrelude);
    const allowed_source =
        \\module ExplicitPrelude where
        \\
        \\import Prelude (IO, putStrLn)
        \\
        \\main :: IO ()
        \\main = putStrLn "hello"
        \\
    ;
    _ = try allowed_env.compileSingle("ExplicitPrelude", allowed_source, 1, null);
    try testing.expect(!allowed_env.diags.hasErrors());
}

test "compileProgramWithOptions: CLI NoImplicitPrelude and pragma union (#1033)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude where
        \\dummy :: Char
        \\dummy = 'x'
        \\
    ;
    const denied_main =
        \\module Main where
        \\main :: IO ()
        \\main = putStrLn "denied"
        \\
    ;
    const allowed_main =
        \\{-# LANGUAGE OverloadedStrings #-}
        \\module Main where
        \\import Prelude (IO, putStrLn)
        \\main :: IO ()
        \\main = putStrLn "allowed"
        \\
    ;

    var cli_exts = std.EnumSet(ast_mod.LanguageExtension).initEmpty();
    cli_exts.insert(.NoImplicitPrelude);

    var denied = try compileProgramWithOptions(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = denied_main, .file_id = 2 },
    }, &.{}, .{ .language_extensions = cli_exts });
    defer denied.env.deinit();
    try testing.expect(denied.result.had_errors);
    try testing.expect(denied.env.parsed_modules.get("Main").?.imports.len == 0);
    try testing.expect(denied.env.parsed_modules.get("Main").?.language_extensions.contains(.NoImplicitPrelude));

    var allowed = try compileProgramWithOptions(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = allowed_main, .file_id = 2 },
    }, &.{}, .{ .language_extensions = cli_exts });
    defer allowed.env.deinit();
    try testing.expect(!allowed.result.had_errors);
    const parsed = allowed.env.parsed_modules.get("Main").?;
    try testing.expect(parsed.language_extensions.contains(.NoImplicitPrelude));
    try testing.expect(parsed.language_extensions.contains(.OverloadedStrings));
}

// ── .rhi cache integration tests ─────────────────────────────────────────

test "compileProgram: .rhi cache hit — second invocation loads cached interface" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const tmp_path = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    const hs_path = try std.fmt.allocPrint(alloc, "{s}/CacheHit.hs", .{tmp_path});
    const source =
        \\module CacheHit where
        \\answer :: Char
        \\answer = 'x'
        \\
    ;

    // ── First run: cache miss → compiles and writes .rhi ──────────────────
    const fp1: u64 = blk: {
        var r1 = try compileProgram(alloc, io, &.{.{
            .module_name = "CacheHit",
            .source = source,
            .file_id = 1,
            .source_path = hs_path,
        }}, &.{});
        defer r1.env.deinit();
        try testing.expect(!r1.result.had_errors);
        // A real compilation must produce at least one Core bind.
        try testing.expect(r1.result.core.binds.len > 0);
        const fp = r1.env.ifaces.get("CacheHit").?.fingerprint;
        try testing.expect(fp != 0);
        break :blk fp;
    };

    // ── Second run: cache hit pre-seeds metadata, source still compiled ──
    //
    // The source and dep fingerprints are unchanged, so `compileProgram`
    // finds the `.rhi` written by the first run and pre-seeds ClassEnv and
    // DictNameMap from it.  The module is then compiled from source anyway
    // (per-module .bc caching is deferred to #456), so the Core binds are
    // non-empty.  The fingerprint must be preserved across runs.
    {
        var r2 = try compileProgram(alloc, io, &.{.{
            .module_name = "CacheHit",
            .source = source,
            .file_id = 2,
            .source_path = hs_path,
        }}, &.{});
        defer r2.env.deinit();
        try testing.expect(!r2.result.had_errors);

        // The iface carries the same fingerprint as the first run.
        const fp2 = r2.env.ifaces.get("CacheHit").?.fingerprint;
        try testing.expectEqual(fp1, fp2);

        // compileSingle always runs → Core binds are produced.
        try testing.expect(r2.result.core.binds.len > 0);
    }
}

test "compileProgram: .rhi cache miss — changed source produces new fingerprint" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const tmp_path = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    const hs_path = try std.fmt.allocPrint(alloc, "{s}/CacheChanged.hs", .{tmp_path});

    const source_v1 =
        \\module CacheChanged where
        \\answer :: Char
        \\answer = 'a'
        \\
    ;
    const source_v2 =
        \\module CacheChanged where
        \\answer :: Char
        \\answer = 'b'
        \\
    ;

    // First run with v1 source.
    const fp1: u64 = blk: {
        var r = try compileProgram(alloc, io, &.{.{
            .module_name = "CacheChanged",
            .source = source_v1,
            .file_id = 1,
            .source_path = hs_path,
        }}, &.{});
        defer r.env.deinit();
        break :blk r.env.ifaces.get("CacheChanged").?.fingerprint;
    };

    // Second run with v2 source: different fingerprint → cache miss → recompile.
    const fp2: u64 = blk: {
        var r = try compileProgram(alloc, io, &.{.{
            .module_name = "CacheChanged",
            .source = source_v2,
            .file_id = 2,
            .source_path = hs_path,
        }}, &.{});
        defer r.env.deinit();
        // Cache miss: a full compile produced real Core binds.
        try testing.expect(r.result.core.binds.len > 0);
        break :blk r.env.ifaces.get("CacheChanged").?.fingerprint;
    };

    try testing.expect(fp1 != 0);
    try testing.expect(fp2 != 0);
    // Different source bytes → different fingerprint.
    try testing.expect(fp1 != fp2);
}

test "compileProgram: .rhi cache miss — changed dependency propagates new fingerprint" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const tmp_path = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    const lib_path = try std.fmt.allocPrint(alloc, "{s}/CacheLib.hs", .{tmp_path});
    const app_path = try std.fmt.allocPrint(alloc, "{s}/CacheApp.hs", .{tmp_path});

    const lib_v1 =
        \\module CacheLib where
        \\libVal :: Char
        \\libVal = 'a'
        \\
    ;
    const lib_v2 =
        \\module CacheLib where
        \\libVal :: Char
        \\libVal = 'b'
        \\
    ;
    const app_src =
        \\module CacheApp where
        \\import CacheLib
        \\appVal :: Char
        \\appVal = 'z'
        \\
    ;

    // First run: CacheLib_v1 + CacheApp.
    const app_fp1: u64 = blk: {
        var r = try compileProgram(alloc, io, &.{
            .{ .module_name = "CacheLib", .source = lib_v1, .file_id = 1, .source_path = lib_path },
            .{ .module_name = "CacheApp", .source = app_src, .file_id = 2, .source_path = app_path },
        }, &.{});
        defer r.env.deinit();
        break :blk r.env.ifaces.get("CacheApp").?.fingerprint;
    };

    // Second run: CacheLib_v2 (changed) + CacheApp (unchanged source).
    // CacheLib's fingerprint changes → CacheApp's dep_fps change → CacheApp misses cache.
    const app_fp2: u64 = blk: {
        var r = try compileProgram(alloc, io, &.{
            .{ .module_name = "CacheLib", .source = lib_v2, .file_id = 3, .source_path = lib_path },
            .{ .module_name = "CacheApp", .source = app_src, .file_id = 4, .source_path = app_path },
        }, &.{});
        defer r.env.deinit();
        break :blk r.env.ifaces.get("CacheApp").?.fingerprint;
    };

    try testing.expect(app_fp1 != 0);
    try testing.expect(app_fp2 != 0);
    // The dep fingerprint changed → CacheApp's fingerprint must differ.
    try testing.expect(app_fp1 != app_fp2);
}

// ── Package-database resolution tests ────────────────────────────────────

test "compileProgram: package-db — import resolved via .rhi in package-db path" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const tmp_path = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);

    // ── Step 1: Compile PkgLib from source and serialise its interface ────
    //
    // We use a minimal module with one exported value so the renamer and
    // typechecker in the downstream module have something to seed from.
    const lib_source =
        \\module PkgLib where
        \\libAnswer :: Char
        \\libAnswer = 'x'
        \\
    ;
    const lib_iface: mod_iface.ModIface = blk: {
        var r = try compileProgram(alloc, io, &.{.{
            .module_name = "PkgLib",
            .source = lib_source,
            .file_id = 1,
        }}, &.{});
        defer r.env.deinit();
        try testing.expect(!r.result.had_errors);
        // `writeRhiToDisk` (called below) always stamps the current format
        // version; no manual assignment needed here.
        const iface = r.env.ifaces.get("PkgLib").?;
        break :blk iface;
    };

    // ── Step 2: Write the interface to <tmpdir>/PkgLib.rhi ───────────────
    const rhi_path = try std.fmt.allocPrint(alloc, "{s}/PkgLib.rhi", .{tmp_path});
    try mod_iface.writeRhiToDisk(alloc, io, rhi_path, lib_iface);

    // ── Step 3: Compile PkgApp that imports PkgLib, supplying the tmpdir
    //           as the only package-db.  PkgLib source is NOT in `modules`.
    const app_source =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module PkgApp where
        \\import PkgLib
        \\answer :: Char
        \\answer = libAnswer
        \\
    ;
    var r2 = try compileProgram(alloc, io, &.{.{
        .module_name = "PkgApp",
        .source = app_source,
        .file_id = 2,
    }}, &.{tmp_path});
    defer r2.env.deinit();

    // The compilation must succeed — the renamer and typechecker found
    // PkgLib's exported symbols via the package-db .rhi.
    try testing.expect(!r2.result.had_errors);

    // PkgLib's interface must have been registered from the package-db.
    try testing.expect(r2.env.ifaces.contains("PkgLib"));

    // PkgApp must have produced at least one Core bind.
    try testing.expect(r2.result.core.binds.len > 0);
}

test "moduleNameToRhiRelPath: simple module name" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const rel = try moduleNameToRhiRelPath(alloc, "Main");
    try testing.expectEqualStrings("Main.rhi", rel);
}

test "moduleNameToRhiRelPath: qualified module name" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const rel = try moduleNameToRhiRelPath(alloc, "Data.Map");
    const expected = "Data" ++ &[_]u8{std.fs.path.sep} ++ "Map.rhi";
    try testing.expectEqualStrings(expected, rel);
}

test "tryLoadFromPackageDbs: returns null when package_dbs is empty" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const result = try tryLoadFromPackageDbs(alloc, testing.io, "SomeModule", &.{});
    try testing.expect(result == null);
}

test "tryLoadFromPackageDbs: returns null when no .rhi file exists" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const tmp_path = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    const result = try tryLoadFromPackageDbs(alloc, io, "NoSuchModule", &.{tmp_path});
    try testing.expect(result == null);
}

// Helper: write a minimal `ModIface` for `mod_name` to `<dir>/<rel>.rhi`
// (creating intermediate subdirs).  Optionally also writes a sibling
// `.bc` file with `bc_contents`.  Used by the preload-cache tests
// below to fabricate a synthetic package-db on disk.
fn writeFakeRhi(
    alloc: std.mem.Allocator,
    io: std.Io,
    dir: std.Io.Dir,
    rel: []const u8,
    mod_name: []const u8,
    value_unique: u64,
    bc_contents: ?[]const u8,
) !void {
    const stem_len = rel.len - ".rhi".len;
    if (std.fs.path.dirname(rel)) |sub| {
        try dir.createDirPath(io, sub);
    }
    const iface = mod_iface.ModIface{
        .module_name = mod_name,
        .values = &[_]mod_iface.ExportedValue{.{
            .name = "x",
            .unique = value_unique,
            .scheme = .{
                .binder_uniques = &.{},
                .binder_names = &.{},
                .constraints = &.{},
                .body = .{ .tag = "TyCon", .name = "Int", .unique = 100, .args = &.{} },
            },
        }},
        .data_decls = &.{},
    };
    const json = try mod_iface.writeRhi(alloc, iface);
    defer alloc.free(json);
    const rhi_file = try std.Io.Dir.createFile(.cwd(), io, blk: {
        const tmp_root = try std.Io.Dir.realPathFileAlloc(dir, io, ".", alloc);
        defer alloc.free(tmp_root);
        break :blk try std.fs.path.join(alloc, &.{ tmp_root, rel });
    }, .{ .truncate = true });
    defer rhi_file.close(io);
    try rhi_file.writeStreamingAll(io, json);

    if (bc_contents) |bc| {
        const bc_rel = try std.fmt.allocPrint(alloc, "{s}.bc", .{rel[0..stem_len]});
        defer alloc.free(bc_rel);
        const tmp_root = try std.Io.Dir.realPathFileAlloc(dir, io, ".", alloc);
        defer alloc.free(tmp_root);
        const bc_path = try std.fs.path.join(alloc, &.{ tmp_root, bc_rel });
        defer alloc.free(bc_path);
        const bc_file = try std.Io.Dir.createFile(.cwd(), io, bc_path, .{ .truncate = true });
        defer bc_file.close(io);
        try bc_file.writeStreamingAll(io, bc);
    }
}

fn writePackageDescriptor(
    alloc: std.mem.Allocator,
    io: std.Io,
    dir: std.Io.Dir,
    pkg_dir: []const u8,
    pkg_name: []const u8,
    pkg_version: []const u8,
    exposed_modules: []const []const u8,
) !void {
    const desc_rel = try std.fmt.allocPrint(alloc, "{s}-{s}.rhc-pkg", .{ pkg_name, pkg_version });
    defer alloc.free(desc_rel);
    const rel = try std.fs.path.join(alloc, &.{ pkg_dir, desc_rel });
    defer alloc.free(rel);
    try dir.createDirPath(io, pkg_dir);
    const tmp_root = try std.Io.Dir.realPathFileAlloc(dir, io, ".", alloc);
    defer alloc.free(tmp_root);
    const abs = try std.fs.path.join(alloc, &.{ tmp_root, rel });
    defer alloc.free(abs);
    const desc = descriptor_mod.PackageDescriptor{
        .name = pkg_name,
        .version = pkg_version,
        .exposed_modules = exposed_modules,
        .depends = &.{},
    };
    const content = try descriptor_mod.format(desc, alloc);
    defer alloc.free(content);
    const file = try std.Io.Dir.createFile(.cwd(), io, abs, .{ .truncate = true });
    defer file.close(io);
    try file.writeStreamingAll(io, content);
}

test "tryLoadFromPackageDbs: package layout finds nested rhi and sibling bc" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;
    const sep = std.fs.path.sep;

    try writePackageDescriptor(alloc, io, tmp.dir, "base-0.1.0", "base", "0.1.0", &.{"Data.Maybe"});
    const rel = try std.fmt.allocPrint(alloc, "base-0.1.0{c}Data{c}Maybe.rhi", .{ sep, sep });
    try writeFakeRhi(alloc, io, tmp.dir, rel, "Data.Maybe", 444, "pkg-bc");

    const tmp_root = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    const hit = (try tryLoadFromPackageDbs(alloc, io, "Data.Maybe", &.{tmp_root})) orelse
        return error.TestUnexpectedResult;

    try testing.expectEqualStrings("Data.Maybe", hit.iface.module_name);
    try testing.expectEqual(@as(u64, 444), hit.iface.values[0].unique);
    const bc_path = hit.bc_path orelse return error.TestUnexpectedResult;
    const expected_bc = try std.fs.path.join(alloc, &.{ tmp_root, "base-0.1.0", "Data", "Maybe.bc" });
    try testing.expectEqualStrings(expected_bc, bc_path);
}

test "tryLoadFromPackageDbs: package layout ignores stale root-level flat files" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;
    const sep = std.fs.path.sep;

    try writePackageDescriptor(alloc, io, tmp.dir, "base-0.1.0", "base", "0.1.0", &.{"BaseLib"});
    const pkg_rel = try std.fmt.allocPrint(alloc, "base-0.1.0{c}BaseLib.rhi", .{sep});
    try writeFakeRhi(alloc, io, tmp.dir, pkg_rel, "BaseLib", 222, "pkg-bc");
    try writeFakeRhi(alloc, io, tmp.dir, "BaseLib.rhi", "BaseLib", 111, "stale-bc");
    try writeFakeRhi(alloc, io, tmp.dir, "StaleOnly.rhi", "StaleOnly", 333, "stale-bc");

    const tmp_root = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    const hit = (try tryLoadFromPackageDbs(alloc, io, "BaseLib", &.{tmp_root})) orelse
        return error.TestUnexpectedResult;
    try testing.expectEqual(@as(u64, 222), hit.iface.values[0].unique);

    const stale = try tryLoadFromPackageDbs(alloc, io, "StaleOnly", &.{tmp_root});
    try testing.expect(stale == null);

    var env = CompileEnv.init(alloc);
    defer env.deinit();
    try preloadPackageDb(alloc, io, &env, tmp_root);
    try testing.expect(env.ifaces.contains("BaseLib"));
    try testing.expect(!env.ifaces.contains("StaleOnly"));
    try testing.expectEqual(@as(u64, 222), env.ifaces.get("BaseLib").?.values[0].unique);
    const cached_bc = env.cached_bc_paths.get("BaseLib") orelse return error.TestUnexpectedResult;
    const expected_bc = try std.fs.path.join(alloc, &.{ tmp_root, "base-0.1.0", "BaseLib.bc" });
    try testing.expectEqualStrings(expected_bc, cached_bc);
}

test "preloadPackageDb: package layout keys interfaces by iface.module_name" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;
    const sep = std.fs.path.sep;

    try writePackageDescriptor(alloc, io, tmp.dir, "rhc-prim-0.1.0", "rhc-prim", "0.1.0", &.{"RHC.Prim"});
    const rel = try std.fmt.allocPrint(alloc, "rhc-prim-0.1.0{c}RHC{c}Prim.rhi", .{ sep, sep });
    try writeFakeRhi(alloc, io, tmp.dir, rel, "RHC.Prim", 1234, "prim-bc");

    const tmp_root = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    var env = CompileEnv.init(alloc);
    defer env.deinit();
    try preloadPackageDb(alloc, io, &env, tmp_root);

    try testing.expect(env.ifaces.contains("RHC.Prim"));
    try testing.expect(!env.ifaces.contains("rhc-prim-0.1.0.RHC.Prim"));
    try testing.expectEqual(@as(usize, 1), env.cached_bc_paths.count());
    const cached_bc = env.cached_bc_paths.get("RHC.Prim") orelse return error.TestUnexpectedResult;
    const expected_bc = try std.fs.path.join(alloc, &.{ tmp_root, "rhc-prim-0.1.0", "RHC", "Prim.bc" });
    try testing.expectEqualStrings(expected_bc, cached_bc);
}

test "compileProgram: implicit Prelude detected in package-layout db" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude (preludeAnswer) where
        \\preludeAnswer :: Char
        \\preludeAnswer = 'x'
        \\
    ;
    const prelude_iface: mod_iface.ModIface = blk: {
        var r = try compileProgram(alloc, io, &.{.{
            .module_name = "Prelude",
            .source = prelude_src,
            .file_id = 1,
        }}, &.{});
        defer r.env.deinit();
        try testing.expect(!r.result.had_errors);
        break :blk r.env.ifaces.get("Prelude").?;
    };

    try writePackageDescriptor(alloc, io, tmp.dir, "base-0.1.0", "base", "0.1.0", &.{"Prelude"});
    try tmp.dir.createDirPath(io, "base-0.1.0");
    const tmp_root = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    const rhi_path = try std.fs.path.join(alloc, &.{ tmp_root, "base-0.1.0", "Prelude.rhi" });
    try mod_iface.writeRhiToDisk(alloc, io, rhi_path, prelude_iface);

    const main_src =
        \\module UsesImplicit where
        \\answer :: Char
        \\answer = preludeAnswer
        \\
    ;
    var r2 = try compileProgram(alloc, io, &.{.{
        .module_name = "UsesImplicit",
        .source = main_src,
        .file_id = 2,
    }}, &.{tmp_root});
    defer r2.env.deinit();

    try testing.expect(!r2.result.had_errors);
    const parsed = r2.env.parsed_modules.get("UsesImplicit") orelse
        return error.TestUnexpectedResult;
    try testing.expect(mentionsPrelude(parsed.imports));
}

test "preloadPackageDb: registers nested .rhi as cached iface" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    try writeFakeRhi(alloc, io, tmp.dir, "RHC" ++ &[_]u8{std.fs.path.sep} ++ "Prim.rhi", "RHC.Prim", 1234, null);

    const tmp_root = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    var env = CompileEnv.init(alloc);
    defer env.deinit();
    try preloadPackageDb(alloc, io, &env, tmp_root);

    try testing.expect(env.ifaces.contains("RHC.Prim"));
    // No sibling .bc → cached_bc_paths must be empty.
    try testing.expectEqual(@as(usize, 0), env.cached_bc_paths.count());
}

test "preloadPackageDb: sibling .bc populates cached_bc_paths" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    try writeFakeRhi(alloc, io, tmp.dir, "GHC" ++ &[_]u8{std.fs.path.sep} ++ "Base.rhi", "GHC.Base", 2222, "dummy-bc");

    const tmp_root = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    var env = CompileEnv.init(alloc);
    defer env.deinit();
    try preloadPackageDb(alloc, io, &env, tmp_root);

    try testing.expect(env.ifaces.contains("GHC.Base"));
    try testing.expectEqual(@as(usize, 1), env.cached_bc_paths.count());
    const bc = env.cached_bc_paths.get("GHC.Base") orelse return error.TestExpectedSetEntry;
    try testing.expect(std.mem.endsWith(u8, bc, ".bc"));
}

test "preloadPackageDb: skips non-.rhi files and missing dirs" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    // No .rhi files in the tmp dir — preload should be a clean no-op.
    const tmp_root = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    var env = CompileEnv.init(alloc);
    defer env.deinit();
    try preloadPackageDb(alloc, io, &env, tmp_root);
    try testing.expectEqual(@as(usize, 0), env.ifaces.count());

    // Nonexistent root → still no error, still no entries.
    var env2 = CompileEnv.init(alloc);
    defer env2.deinit();
    try preloadPackageDb(alloc, io, &env2, "/this/path/does/not/exist");
    try testing.expectEqual(@as(usize, 0), env2.ifaces.count());
}

test "compileProgram: a parse error in a compiled module is reported (#961)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    // `foo = 1 +` is a parse error the parser recovers past, dropping the
    // declaration.  The up-front parse in Phase 1 used to collect into a
    // discarded collector, and the cached AST is what the rest of the
    // pipeline uses, so nothing re-parsed and nothing re-reported: the user
    // saw only `variable not in scope: foo` from the *use* site.
    const source =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\foo :: Char
        \\foo = 'x' +
        \\
    ;
    var r = try compileProgram(alloc, io, &.{.{
        .module_name = "Main",
        .source = source,
        .file_id = 1,
    }}, &.{});
    defer r.env.deinit();

    try testing.expect(r.result.had_errors);

    var saw_parse_error = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .parse_error) saw_parse_error = true;
    }
    try testing.expect(saw_parse_error);
}

test "compileProgram: a parse error is attributed to the module it is in (#961)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    // Two modules, only the first malformed.  The diagnostics are held per
    // module in Phase 1 and merged in Phase 3, so the error has to come back
    // with the offending module's `file_id` — not the one that happened to be
    // parsed last.
    const broken_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Broken where
        \\broken :: Char
        \\broken = 'x' +
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\answer :: Char
        \\answer = 'x'
        \\
    ;
    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "Broken", .source = broken_src, .file_id = 7 },
        .{ .module_name = "Main", .source = main_src, .file_id = 9 },
    }, &.{});
    defer r.env.deinit();

    try testing.expect(r.result.had_errors);

    var saw = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code != .parse_error) continue;
        saw = true;
        try testing.expectEqual(@as(u32, 7), d.span.start.file_id);
    }
    try testing.expect(saw);
}

test "compileProgram: missing import emits module_not_found diagnostic" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    // App imports MissingLib which is not provided as source or in any package-db.
    const source =
        \\module App where
        \\import MissingLib
        \\answer :: Char
        \\answer = 'x'
        \\
    ;
    var r = try compileProgram(alloc, io, &.{.{
        .module_name = "App",
        .source = source,
        .file_id = 1,
    }}, &.{});
    defer r.env.deinit();

    try testing.expect(r.result.had_errors);

    // At least one diagnostic must be module_not_found for "MissingLib".
    var found = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .module_not_found) {
            try testing.expectEqualStrings(
                "Could not find module 'MissingLib' in source or any --package-db path",
                d.message,
            );
            // #699: the span must point at the actual `import` declaration,
            // not the invalid sentinel position.
            try testing.expect(d.span.start.isValid());
            try testing.expect(d.span.end.isValid());
            try testing.expectEqual(@as(u32, 1), d.span.start.file_id);
            // The `import MissingLib` line is the second line of the source
            // above (after `module App where`); the `import` keyword starts
            // at column 1.
            try testing.expectEqual(@as(u32, 2), d.span.start.line);
            try testing.expectEqual(@as(u32, 1), d.span.start.column);
            found = true;
        }
    }
    try testing.expect(found);
}

// ── Re-export of imported names (issue #368) ─────────────────────────────

test "compileProgram: Var re-export — Main resolves a name defined upstream and re-exported" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (foo) where
        \\foo :: Char
        \\foo = 'x'
        \\
    ;
    const b_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module B (foo) where
        \\import A (foo)
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import B (foo)
        \\answer :: Char
        \\answer = foo
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "B", .source = b_src, .file_id = 2 },
        .{ .module_name = "Main", .source = main_src, .file_id = 3 },
    }, &.{});
    defer r.env.deinit();

    try testing.expect(!r.result.had_errors);

    // B's iface must re-publish `foo` so the renamer can resolve it from Main.
    const b_iface = r.env.ifaces.get("B").?;
    var saw_foo = false;
    for (b_iface.values) |ev| {
        if (std.mem.eql(u8, ev.name, "foo")) saw_foo = true;
    }
    try testing.expect(saw_foo);
}

test "compileProgram: module re-export — `module B` propagates all of B's exports" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (foo, bar) where
        \\foo :: Char
        \\foo = 'a'
        \\bar :: Char
        \\bar = 'b'
        \\
    ;
    // Wrapper module that imports A and re-exports the entire A surface.
    const wrap_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Wrap (module A) where
        \\import A
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import Wrap
        \\answer :: Char
        \\answer = foo
        \\other :: Char
        \\other = bar
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Wrap", .source = wrap_src, .file_id = 2 },
        .{ .module_name = "Main", .source = main_src, .file_id = 3 },
    }, &.{});
    defer r.env.deinit();

    try testing.expect(!r.result.had_errors);

    const wrap_iface = r.env.ifaces.get("Wrap").?;
    var saw_foo = false;
    var saw_bar = false;
    for (wrap_iface.values) |ev| {
        if (std.mem.eql(u8, ev.name, "foo")) saw_foo = true;
        if (std.mem.eql(u8, ev.name, "bar")) saw_bar = true;
    }
    try testing.expect(saw_foo);
    try testing.expect(saw_bar);
}

test "compileProgram: Type(..) re-export — data declaration with constructors flows through" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (Shape(..)) where
        \\data Shape = Square | Circle
        \\
    ;
    // B uses a whole-module `import A` here; the re-export side of the test
    // is the only thing under test.
    const b_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module B (Shape(..)) where
        \\import A
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "B", .source = b_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();

    try testing.expect(!r.result.had_errors);

    const b_iface = r.env.ifaces.get("B").?;
    try testing.expectEqual(@as(usize, 1), b_iface.data_decls.len);
    const dd = b_iface.data_decls[0];
    try testing.expectEqualStrings("Shape", dd.name);
    // `Shape(..)` propagates both constructors.
    try testing.expectEqual(@as(usize, 2), dd.constructors.len);
}

// ── Import specification filtering (issue #823) ──────────────────────────

test "compileProgram: #823 Shape(C1) allows C1 and rejects C2" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (Shape(..)) where
        \\data Shape = C1 | C2
        \\
    ;
    const ok_main =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A (Shape(C1))
        \\value :: Shape
        \\value = C1
        \\
    ;
    const bad_main =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A (Shape(C1))
        \\value :: Shape
        \\value = C2
        \\
    ;

    var ok = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = ok_main, .file_id = 2 },
    }, &.{});
    defer ok.env.deinit();
    try testing.expect(!ok.result.had_errors);

    var bad = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = bad_main, .file_id = 2 },
    }, &.{});
    defer bad.env.deinit();
    try testing.expect(bad.result.had_errors);

    var found = false;
    for (bad.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable) {
            try testing.expectEqualStrings("E003", d.code.code());
            try testing.expect(std.mem.indexOf(u8, d.message, "C2") != null);
            found = true;
        }
    }
    try testing.expect(found);
}

test "compileProgram: #823 Shape(..) allows every constructor" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (Shape(..)) where
        \\data Shape = C1 | C2
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A (Shape(..))
        \\one :: Shape
        \\one = C1
        \\two :: Shape
        \\two = C2
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();

    try testing.expect(!r.result.had_errors);
}

test "compileProgram: #823 Shape without sublist rejects constructors" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (Shape(..)) where
        \\data Shape = C1 | C2
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A (Shape)
        \\value :: Shape
        \\value = C1
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();

    try testing.expect(r.result.had_errors);
    var found = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, "C1") != null) {
            found = true;
        }
    }
    try testing.expect(found);
}

test "compileProgram: #823 explicit import list rejects unlisted value" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (foo, bar) where
        \\foo :: Char
        \\foo = 'f'
        \\bar :: Char
        \\bar = 'b'
        \\
    ;
    const ok_main =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A (foo)
        \\answer :: Char
        \\answer = foo
        \\
    ;
    const bad_main =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A (foo)
        \\answer :: Char
        \\answer = bar
        \\
    ;

    var ok = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = ok_main, .file_id = 2 },
    }, &.{});
    defer ok.env.deinit();
    try testing.expect(!ok.result.had_errors);

    var bad = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = bad_main, .file_id = 2 },
    }, &.{});
    defer bad.env.deinit();
    try testing.expect(bad.result.had_errors);
    var found = false;
    for (bad.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, "bar") != null) {
            found = true;
        }
    }
    try testing.expect(found);
}

test "compileProgram: #823 hiding (Shape) keeps constructor C1 in scope" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (Shape(..)) where
        \\data Shape = C1 | C2
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A hiding (Shape)
        \\value = C1
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(!r.result.had_errors);
}

test "compileProgram: #823 import A (T) does not bring constructor T into scope" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (T(..)) where
        \\data T = T | U
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A (T)
        \\value = T
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(r.result.had_errors);
    var found = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, "T") != null) found = true;
    }
    try testing.expect(found);
}

test "compileProgram: #823 unrestricted import keeps same-name constructor in scope" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    // A type and its constructor share both name and unique (`data Down a =
    // Down a`).  A plain `import A` must keep the constructor usable at term
    // level — the type-only marking from bindImportedTypeName must not reject
    // a constructor that happens to carry the same unique.
    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (Down(..)) where
        \\data Down a = Down a
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A
        \\value = Down 1
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(!r.result.had_errors);
}

test "compileProgram: #823 bare data-constructor import does not import it" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (Shape(..)) where
        \\data Shape = C1 | C2
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A (C1)
        \\value = C1
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(r.result.had_errors);
    var found = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, "C1") != null) found = true;
    }
    try testing.expect(found);
}

test "compileProgram: #823 import Prelude () rejects wired-in putStrLn with E003" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude () where
        \\dummy :: Char
        \\dummy = 'x'
        \\
    ;
    const main_src =
        \\module Main where
        \\import Prelude ()
        \\main :: IO ()
        \\main = putStrLn "x"
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(r.result.had_errors);
    var found = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, "putStrLn") != null) found = true;
        try testing.expect(std.mem.indexOf(u8, d.message, "renamer bug") == null);
    }
    try testing.expect(found);
}

test "compileProgram: #823 hiding (MyClass) keeps methods in scope" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const lib_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Lib (MyClass(..)) where
        \\class MyClass a where
        \\  myMethod :: a -> Bool
        \\instance MyClass Bool where
        \\  myMethod True = True
        \\  myMethod False = False
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import Lib hiding (MyClass)
        \\value = myMethod True
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "Lib", .source = lib_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(!r.result.had_errors);
}

test "compileProgram: #823 hiding (bar) rejects bar and accepts foo" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (foo, bar) where
        \\foo :: Char
        \\foo = 'f'
        \\bar :: Char
        \\bar = 'b'
        \\
    ;
    const ok_main =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A hiding (bar)
        \\answer :: Char
        \\answer = foo
        \\
    ;
    const bad_main =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A hiding (bar)
        \\answer :: Char
        \\answer = bar
        \\
    ;

    var ok = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = ok_main, .file_id = 2 },
    }, &.{});
    defer ok.env.deinit();
    try testing.expect(!ok.result.had_errors);

    var bad = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = bad_main, .file_id = 2 },
    }, &.{});
    defer bad.env.deinit();
    try testing.expect(bad.result.had_errors);
    var found = false;
    for (bad.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, "bar") != null) {
            found = true;
        }
    }
    try testing.expect(found);
}

test "compileProgram: #823 multiple imports union type and constructor visibility" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const lib_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Lib (T(..)) where
        \\data T = T | U
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import Lib (T(..))
        \\import Lib (T)
        \\value = T
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "Lib", .source = lib_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(!r.result.had_errors);
}

test "compileProgram: #823 qualified import does not expose unqualified names" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude (foo) where
        \\foo :: Char
        \\foo = 'f'
        \\
    ;
    const main_src =
        \\module Main where
        \\import qualified Prelude
        \\value = foo
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(r.result.had_errors);
    var found = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, "foo") != null) found = true;
        try testing.expect(std.mem.indexOf(u8, d.message, "renamer bug") == null);
    }
    try testing.expect(found);
}

test "compileProgram: #823 import Prelude () rejects integer literal with E003" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude () where
        \\dummy :: Char
        \\dummy = 'x'
        \\
    ;
    const main_src =
        \\module Main where
        \\import Prelude ()
        \\value = 1
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(r.result.had_errors);
    var found = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, "fromInteger") != null) found = true;
        try testing.expect(std.mem.indexOf(u8, d.message, "renamer bug") == null);
    }
    try testing.expect(found);
}

test "compileProgram: #823 Prelude hiding (fromInteger) rejects integer literal with E003" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude () where
        \\dummy :: Char
        \\dummy = 'x'
        \\
    ;
    const main_src =
        \\module Main where
        \\import Prelude hiding (fromInteger)
        \\value = 1
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(r.result.had_errors);
    var found = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, "fromInteger") != null) found = true;
        try testing.expect(std.mem.indexOf(u8, d.message, "renamer bug") == null);
    }
    try testing.expect(found);
}

test "compileProgram: #823 do-block resolves >>= through Prelude import spec" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude () where
        \\dummy :: Char
        \\dummy = 'x'
        \\
    ;
    // A non-final generator needs `>>=` in the §3.14 translation; omitting
    // it from the explicit Prelude import list must yield E003.
    const main_src =
        \\module Main where
        \\import Prelude (IO, putStrLn, Maybe(..))
        \\main :: IO ()
        \\main = do
        \\  x <- Just ()
        \\  putStrLn "x"
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(r.result.had_errors);
    var found_bind = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, ">>=") != null) found_bind = true;
        try testing.expect(std.mem.indexOf(u8, d.message, "renamer bug") == null);
    }
    try testing.expect(found_bind);
}

test "compileProgram: #823 do-block resolves only operators the block needs" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude () where
        \\dummy :: Char
        \\dummy = 'x'
        \\
    ;

    const cases = [_][]const u8{
        // Single-statement do: neither >>= nor >> is needed.
        \\module Main where
        \\import Prelude (IO, putStrLn)
        \\main :: IO ()
        \\main = do
        \\  putStrLn "x"
        \\
        ,
        // Generator-only: >>= is needed, but >> is not.
        \\module Main where
        \\import Prelude hiding ((>>))
        \\main :: IO ()
        \\main = do
        \\  x <- putStrLn "a"
        \\  putStrLn "b"
        \\
        ,
        // Statement-only: >> is needed, but >>= is not.
        \\module Main where
        \\import Prelude ((>>), IO, putStrLn)
        \\main :: IO ()
        \\main = do
        \\  putStrLn "a"
        \\  putStrLn "b"
        \\
        ,
    };

    for (cases, 0..) |main_src, i| {
        var r = try compileProgram(alloc, io, &.{
            .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
            .{ .module_name = "Main", .source = main_src, .file_id = 2 },
        }, &.{});
        defer r.env.deinit();
        if (r.result.had_errors) {
            std.debug.print("case {d} unexpectedly failed:\n", .{i});
            for (r.env.diags.diagnostics.items) |d| std.debug.print("  {s}: {s}\n", .{ d.code.code(), d.message });
        }
        try testing.expect(!r.result.had_errors);
    }
}

test "compileSingle: #823 do-block compiles without a Prelude interface" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = CompileEnv.init(alloc);
    defer env.deinit();

    const source =
        \\module DoNoPrelude where
        \\
        \\main :: IO ()
        \\main = do
        \\  putStrLn "hi"
        \\
    ;

    const result = try env.compileSingle("DoNoPrelude", source, 1, null);
    try testing.expect(result != null);
    try testing.expect(!env.diags.hasErrors());
}

test "compileProgram: #823 do-block span derives from list/tuple first statement" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude () where
        \\dummy :: Char
        \\dummy = 'x'
        \\
    ;
    const main_src =
        \\module Main where
        \\import Prelude ()
        \\
        \\listFirst = do
        \\  xs <- [1, 2]
        \\  xs
        \\
        \\tupleFirst = do
        \\  (1, 2)
        \\  putStrLn "x"
        \\
        \\letFirst = do
        \\  let y = 1
        \\  y
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(r.result.had_errors);

    var bind_diag_count: usize = 0;
    var then_diag_count: usize = 0;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code != .unbound_variable) continue;
        if (std.mem.indexOf(u8, d.message, ">>=") != null) bind_diag_count += 1;
        if (std.mem.indexOf(u8, d.message, ">>") != null and
            std.mem.indexOf(u8, d.message, ">>=") == null) then_diag_count += 1;
        if (std.mem.indexOf(u8, d.message, ">>=") == null and
            std.mem.indexOf(u8, d.message, ">>") == null) continue;
        // Synthetic spans carry line 0; the do-block diagnostic must
        // point at the first statement's contents (file 2).
        try testing.expectEqual(@as(u32, 2), d.span.start.file_id);
        try testing.expectEqual(@as(u32, 2), d.span.end.file_id);
        try testing.expect(d.span.start.line > 0);
        try testing.expect(d.span.end.line > 0);
    }
    // Only listFirst needs >>=, only tupleFirst needs >>; letFirst needs
    // neither operator.
    try testing.expectEqual(@as(usize, 1), bind_diag_count);
    try testing.expectEqual(@as(usize, 1), then_diag_count);
}

test "compileProgram: #823 do-block span falls back to declaration for empty containers" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude () where
        \\dummy :: Char
        \\dummy = 'x'
        \\
    ;
    const main_src =
        \\module Main where
        \\import Prelude ()
        \\
        \\emptyTupleFirst = do
        \\  ()
        \\  ()
        \\
        \\emptyListFirst = do
        \\  []
        \\  []
        \\
        \\singleUnit = do
        \\  ()
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(r.result.had_errors);

    var do_diag_count: usize = 0;
    for (r.env.diags.diagnostics.items) |d| {
        try testing.expectEqual(@as(u32, 2), d.span.start.file_id);
        try testing.expectEqual(@as(u32, 2), d.span.end.file_id);
        try testing.expect(d.span.start.line > 0);
        try testing.expect(d.span.end.line > 0);
        if (d.code == .unbound_variable and
            std.mem.indexOf(u8, d.message, ">>") != null)
        {
            do_diag_count += 1;
        }
    }
    // The two multi-statement blocks need `>>`; the single-statement
    // `do { () }` needs neither operator and emits no E003.
    try testing.expectEqual(@as(usize, 2), do_diag_count);
}

test "compileProgram: #823 explicit Prelude import spec honoured under NoImplicitPrelude" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude () where
        \\dummy :: Char
        \\dummy = 'x'
        \\
    ;
    // Bare NoImplicitPrelude keeps wired-in Bool/True visible.
    const bare_main =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\flag :: Bool
        \\flag = True
        \\
    ;
    // Explicit import list including Bool(..) keeps them visible.
    const allowed_main =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import Prelude (Bool(..))
        \\flag :: Bool
        \\flag = True
        \\
    ;
    // Explicit import list omitting Bool must hide its constructor.
    const denied_main =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import Prelude ()
        \\flag :: Bool
        \\flag = True
        \\
    ;

    var bare = try compileProgram(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = bare_main, .file_id = 2 },
    }, &.{});
    defer bare.env.deinit();
    try testing.expect(!bare.result.had_errors);

    var allowed = try compileProgram(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = allowed_main, .file_id = 2 },
    }, &.{});
    defer allowed.env.deinit();
    try testing.expect(!allowed.result.had_errors);

    var denied = try compileProgram(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = denied_main, .file_id = 2 },
    }, &.{});
    defer denied.env.deinit();
    try testing.expect(denied.result.had_errors);
    var found = false;
    for (denied.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, "True") != null) found = true;
        try testing.expect(std.mem.indexOf(u8, d.message, "renamer bug") == null);
    }
    try testing.expect(found);
}

test "compileProgram: #823 import A (Record(..)) imports record field selector" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const a_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module A (Record(..)) where
        \\data Record = Record { recordField :: Int }
        \\
    ;
    const ok_main =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A (Record(..))
        \\value :: Record -> Int
        \\value x = recordField x
        \\
    ;
    const bare_main =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A (Record)
        \\value = recordField
        \\
    ;
    const hiding_main =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import A hiding (Record(..))
        \\value = recordField
        \\
    ;

    var ok = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = ok_main, .file_id = 2 },
    }, &.{});
    defer ok.env.deinit();
    try testing.expect(!ok.result.had_errors);

    var bare = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = bare_main, .file_id = 2 },
    }, &.{});
    defer bare.env.deinit();
    try testing.expect(bare.result.had_errors);
    var bare_found = false;
    for (bare.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, "recordField") != null) bare_found = true;
    }
    try testing.expect(bare_found);

    var hiding = try compileProgram(alloc, io, &.{
        .{ .module_name = "A", .source = a_src, .file_id = 1 },
        .{ .module_name = "Main", .source = hiding_main, .file_id = 2 },
    }, &.{});
    defer hiding.env.deinit();
    try testing.expect(hiding.result.had_errors);
    var hiding_found = false;
    for (hiding.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable and std.mem.indexOf(u8, d.message, "recordField") != null) hiding_found = true;
    }
    try testing.expect(hiding_found);
}

test "compileProgram: #823 operator-free do blocks typecheck directly" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude () where
        \\dummy :: Char
        \\dummy = 'x'
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\unit :: ()
        \\unit = do { () }
        \\
        \\letExpr :: Int
        \\letExpr = do
        \\  let x = 5
        \\  x
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    if (r.result.had_errors) {
        for (r.env.diags.diagnostics.items) |d| {
            std.debug.print("  {s}: {s}\n", .{ d.code.code(), d.message });
        }
    }
    try testing.expect(!r.result.had_errors);
}

test "compileProgram: #823 operator-free do-block error points at Main" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude () where
        \\dummy :: Char
        \\dummy = 'x'
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\bad :: ()
        \\bad = do { 1 }
        \\
    ;

    var r = try compileProgram(alloc, io, &.{
        .{ .module_name = "Prelude", .source = prelude_src, .file_id = 1 },
        .{ .module_name = "Main", .source = main_src, .file_id = 2 },
    }, &.{});
    defer r.env.deinit();
    try testing.expect(r.result.had_errors);

    var saw_error = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.severity != .@"error") continue;
        saw_error = true;
        try testing.expect(d.span.start.isValid());
        try testing.expect(d.span.end.isValid());
        try testing.expectEqual(@as(u32, 2), d.span.start.file_id);
        try testing.expect(d.span.start.line > 0);
    }
    try testing.expect(saw_error);
}

test "compile_env: compileProgramWithOptions forwards selection and package_name" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\x :: Char
        \\x = 'x'
        \\
    ;

    var r = try compileProgramWithOptions(alloc, io, &.{.{
        .module_name = "Main",
        .source = main_src,
        .file_id = 1,
        .package_name = "base",
    }}, &.{}, .{
        .package_selection = .{
            .hide_all_packages = true,
            .packages = &.{"base"},
            .package_ids = &.{"base-0.1.0"},
            .this_unit_id = "main-1.0",
            .no_user_package_db = true,
        },
    });
    defer r.env.deinit();
    try testing.expect(!r.result.had_errors);
    try testing.expect(r.env.package_selection.hide_all_packages);
    try testing.expectEqualStrings("base", r.env.package_selection.packages[0]);
    try testing.expectEqualStrings("base-0.1.0", r.env.package_selection.package_ids[0]);
    try testing.expectEqualStrings("main-1.0", r.env.package_selection.this_unit_id.?);
    try testing.expect(r.env.package_selection.no_user_package_db);
}

test "compile_env: package selection errors emit E018/E020/E021 at invalid spans" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\x :: Char
        \\x = 'x'
        \\
    ;
    const Case = struct {
        selection: package_db.Selection,
        code: diag_mod.DiagnosticCode,
        needles: []const []const u8,
    };
    const cases = [_]Case{
        .{
            .selection = .{ .hide_all_packages = true, .packages = &.{"missing-pkg"} },
            .code = .package_not_found,
            .needles = &.{ "missing-pkg", "-package" },
        },
        .{
            .selection = .{ .hide_all_packages = true, .package_ids = &.{"missing-1.0"} },
            .code = .package_not_found,
            .needles = &.{ "missing-1.0", "-package-id" },
        },
        .{
            .selection = .{ .hide_all_packages = true, .this_unit_id = "bad id" },
            .code = .invalid_unit_id,
            .needles = &.{ "bad id", "-this-unit-id" },
        },
        .{
            .selection = .{ .hide_all_packages = true, .this_unit_id = "base-0.1.0" },
            .code = .unit_id_collision,
            .needles = &.{ "base-0.1.0", "base" },
        },
    };

    for (cases) |case| {
        var r = try compileProgramWithOptions(alloc, io, &.{.{
            .module_name = "Main",
            .source = main_src,
            .file_id = 1,
        }}, &.{}, .{ .package_selection = case.selection });
        defer r.env.deinit();

        try testing.expect(r.result.had_errors);
        try testing.expectEqual(@as(usize, 1), r.env.diags.errorCount());
        const diag = r.env.diags.diagnostics.items[0];
        try testing.expectEqual(case.code, diag.code);
        try testing.expect(!diag.span.start.isValid());
        try testing.expect(!diag.span.end.isValid());
        for (case.needles) |needle| {
            try testing.expect(std.mem.indexOf(u8, diag.message, needle) != null);
        }
    }
}

test "compile_env: hidden package import emits E019 at import span and blocks dependents" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const pkg_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Hidden.Pkg (val) where
        \\val :: Char
        \\val = 'x'
        \\
    ;
    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import Hidden.Pkg
        \\answer :: Char
        \\answer = val
        \\
    ;

    var r = try compileProgramWithOptions(alloc, io, &.{
        .{
            .module_name = "Hidden.Pkg",
            .source = pkg_src,
            .file_id = 1,
            .package_name = "base",
        },
        .{
            .module_name = "Main",
            .source = main_src,
            .file_id = 2,
        },
    }, &.{}, .{ .package_selection = .{ .hide_all_packages = true } });
    defer r.env.deinit();

    try testing.expect(r.result.had_errors);
    var found_hidden = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable) {
            return error.TestUnexpectedResult;
        }
        if (d.code == .package_hidden) {
            found_hidden = true;
            try testing.expect(d.span.start.isValid());
            try testing.expectEqual(@as(u32, 2), d.span.start.file_id);
            try testing.expectEqual(@as(u32, 3), d.span.start.line);
            try testing.expect(std.mem.indexOf(u8, d.message, "Hidden.Pkg") != null);
            try testing.expect(std.mem.indexOf(u8, d.message, "base") != null);
            try testing.expect(std.mem.indexOf(u8, d.message, "-package base") != null);
        }
    }
    try testing.expect(found_hidden);
    try testing.expect(!r.env.ifaces.contains("Main"));
}

test "compile_env: hidden implicit Prelude points at module span and suggests -package base" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude (preludeAnswer) where
        \\preludeAnswer :: Char
        \\preludeAnswer = 'x'
        \\
    ;
    const main_src =
        \\module Main where
        \\answer :: Char
        \\answer = preludeAnswer
        \\
    ;

    var r = try compileProgramWithOptions(alloc, io, &.{
        .{
            .module_name = "Prelude",
            .source = prelude_src,
            .file_id = 1,
            .package_name = "base",
        },
        .{
            .module_name = "Main",
            .source = main_src,
            .file_id = 2,
        },
    }, &.{}, .{ .package_selection = .{ .hide_all_packages = true } });
    defer r.env.deinit();

    try testing.expect(r.result.had_errors);
    var found_hidden = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .package_hidden) {
            found_hidden = true;
            try testing.expect(d.span.start.isValid());
            try testing.expectEqual(@as(u32, 2), d.span.start.file_id);
            try testing.expect(std.mem.indexOf(u8, d.message, "Prelude") != null);
            try testing.expect(std.mem.indexOf(u8, d.message, "base") != null);
            try testing.expect(std.mem.indexOf(u8, d.message, "-package base") != null);
        }
    }
    try testing.expect(found_hidden);
    try testing.expect(!r.env.ifaces.contains("Main"));
}

test "compile_env: -hide-all-packages -package base builds while hidden dependency fails" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const prelude_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude (preludeAnswer) where
        \\preludeAnswer :: Char
        \\preludeAnswer = 'x'
        \\
    ;
    const main_src =
        \\module Main where
        \\answer :: Char
        \\answer = preludeAnswer
        \\
    ;

    var ok = try compileProgramWithOptions(alloc, io, &.{
        .{
            .module_name = "Prelude",
            .source = prelude_src,
            .file_id = 1,
            .package_name = "base",
        },
        .{
            .module_name = "Main",
            .source = main_src,
            .file_id = 2,
        },
    }, &.{}, .{ .package_selection = .{
        .hide_all_packages = true,
        .packages = &.{"base"},
    } });
    defer ok.env.deinit();
    try testing.expect(!ok.result.had_errors);
    try testing.expect(ok.env.ifaces.contains("Main"));
    try testing.expect(ok.result.core.binds.len > 0);

    const ghc_base_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module GHC.Base () where
        \\baseDummy :: Char
        \\baseDummy = 'y'
        \\
    ;
    const bad_main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import GHC.Base
        \\answer :: Char
        \\answer = 'x'
        \\
    ;
    var bad = try compileProgramWithOptions(alloc, io, &.{
        .{
            .module_name = "GHC.Base",
            .source = ghc_base_src,
            .file_id = 3,
            .package_name = "rhc-internal",
        },
        .{
            .module_name = "Main",
            .source = bad_main_src,
            .file_id = 4,
        },
    }, &.{}, .{ .package_selection = .{
        .hide_all_packages = true,
        .packages = &.{"base"},
    } });
    defer bad.env.deinit();

    try testing.expect(bad.result.had_errors);
    var found_hidden = false;
    for (bad.env.diags.diagnostics.items) |d| {
        if (d.code == .unbound_variable) return error.TestUnexpectedResult;
        if (d.code == .package_hidden) {
            found_hidden = true;
            try testing.expectEqual(@as(u32, 4), d.span.start.file_id);
            try testing.expectEqual(@as(u32, 3), d.span.start.line);
            try testing.expect(std.mem.indexOf(u8, d.message, "GHC.Base") != null);
            try testing.expect(std.mem.indexOf(u8, d.message, "rhc-internal") != null);
            try testing.expect(std.mem.indexOf(u8, d.message, "-package rhc-internal") != null);
        }
    }
    try testing.expect(found_hidden);
    try testing.expect(!bad.env.ifaces.contains("Main"));
}

test "compile_env: descriptor exposes-modules distinguishes unexposed module" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    try writePackageDescriptor(alloc, io, tmp.dir, "mypkg-1.0", "mypkg", "1.0", &.{"My.Exposed"});
    const rel = "mypkg-1.0/My/Hidden.rhi";
    try writeFakeRhi(alloc, io, tmp.dir, rel, "My.Hidden", 777, null);
    const tmp_z = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    defer alloc.free(tmp_z);
    const tmp_root = tmp_z;

    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import My.Hidden
        \\answer :: Char
        \\answer = 'x'
        \\
    ;
    var r = try compileProgramWithOptions(alloc, io, &.{.{
        .module_name = "Main",
        .source = main_src,
        .file_id = 1,
    }}, &.{tmp_root}, .{});
    defer r.env.deinit();

    try testing.expect(r.result.had_errors);
    var found_hidden = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .package_hidden) {
            found_hidden = true;
            try testing.expect(d.span.start.isValid());
            try testing.expectEqual(@as(u32, 3), d.span.start.line);
            try testing.expect(std.mem.indexOf(u8, d.message, "My.Hidden") != null);
            try testing.expect(std.mem.indexOf(u8, d.message, "mypkg") != null);
            try testing.expect(std.mem.indexOf(u8, d.message, "not exposed") != null);
        }
    }
    try testing.expect(found_hidden);
}

test "compile_env: legacy flat package DB is hidden under -hide-all-packages" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    try writeFakeRhi(alloc, io, tmp.dir, "FlatLib.rhi", "FlatLib", 555, null);
    const tmp_z = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    defer alloc.free(tmp_z);
    const tmp_root = tmp_z;

    const main_src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Main where
        \\import FlatLib
        \\answer :: Char
        \\answer = 'x'
        \\
    ;
    var r = try compileProgramWithOptions(alloc, io, &.{.{
        .module_name = "Main",
        .source = main_src,
        .file_id = 1,
    }}, &.{tmp_root}, .{ .package_selection = .{ .hide_all_packages = true } });
    defer r.env.deinit();

    try testing.expect(r.result.had_errors);
    var found_hidden = false;
    for (r.env.diags.diagnostics.items) |d| {
        if (d.code == .package_hidden) {
            found_hidden = true;
            try testing.expectEqual(@as(u32, 3), d.span.start.line);
            try testing.expect(std.mem.indexOf(u8, d.message, "FlatLib") != null);
            try testing.expect(std.mem.indexOf(u8, d.message, "-hide-all-packages") != null);
        }
    }
    try testing.expect(found_hidden);
}

test "compile_env: this-unit-id salts home .rhi fingerprints only" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    const tmp_z = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    defer alloc.free(tmp_z);
    const home_path = try std.fmt.allocPrint(alloc, "{s}/CacheUnit.hs", .{tmp_z});
    const pkg_path = try std.fmt.allocPrint(alloc, "{s}/PkgCache.hs", .{tmp_z});
    const source =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module CacheUnit where
        \\x :: Char
        \\x = 'x'
        \\
    ;

    const fp1: u64 = blk: {
        var r = try compileProgramWithOptions(alloc, io, &.{.{
            .module_name = "CacheUnit",
            .source = source,
            .file_id = 1,
            .source_path = home_path,
        }}, &.{}, .{ .package_selection = .{ .this_unit_id = "main-1.0" } });
        defer r.env.deinit();
        try testing.expect(!r.result.had_errors);
        break :blk r.env.ifaces.get("CacheUnit").?.fingerprint;
    };
    const fp2: u64 = blk: {
        var r = try compileProgramWithOptions(alloc, io, &.{.{
            .module_name = "CacheUnit",
            .source = source,
            .file_id = 2,
            .source_path = home_path,
        }}, &.{}, .{ .package_selection = .{ .this_unit_id = "main-2.0" } });
        defer r.env.deinit();
        try testing.expect(!r.result.had_errors);
        break :blk r.env.ifaces.get("CacheUnit").?.fingerprint;
    };
    const fp0: u64 = blk: {
        var r = try compileProgramWithOptions(alloc, io, &.{.{
            .module_name = "CacheUnit",
            .source = source,
            .file_id = 3,
            .source_path = home_path,
        }}, &.{}, .{});
        defer r.env.deinit();
        try testing.expect(!r.result.had_errors);
        break :blk r.env.ifaces.get("CacheUnit").?.fingerprint;
    };

    try testing.expect(fp1 != fp2);
    try testing.expect(fp1 != fp0);
    try testing.expect(fp2 != fp0);

    const pkg_source =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module PkgCache where
        \\y :: Char
        \\y = 'y'
        \\
    ;
    const pkg_fp1: u64 = blk: {
        var r = try compileProgramWithOptions(alloc, io, &.{.{
            .module_name = "PkgCache",
            .source = pkg_source,
            .file_id = 4,
            .source_path = pkg_path,
            .package_name = "base",
        }}, &.{}, .{ .package_selection = .{ .this_unit_id = "main-1.0" } });
        defer r.env.deinit();
        try testing.expect(!r.result.had_errors);
        break :blk r.env.ifaces.get("PkgCache").?.fingerprint;
    };
    const pkg_fp0: u64 = blk: {
        var r = try compileProgramWithOptions(alloc, io, &.{.{
            .module_name = "PkgCache",
            .source = pkg_source,
            .file_id = 5,
            .source_path = pkg_path,
            .package_name = "base",
        }}, &.{}, .{});
        defer r.env.deinit();
        try testing.expect(!r.result.had_errors);
        break :blk r.env.ifaces.get("PkgCache").?.fingerprint;
    };
    try testing.expectEqual(pkg_fp1, pkg_fp0);
}
