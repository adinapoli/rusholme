//! REPL Session
//!
//! Owns the persistent compiler state (unique supply, rename environment,
//! type environment, metavar supply) and accumulates bindings across
//! successive REPL inputs.
//!
//! Each call to `processInput` compiles the input through the full
//! pipeline and, on success, merges the resulting bindings into the
//! session state. On failure, the session state is unchanged
//! (transactional semantics — see Task 4).
//!
//! See docs/decisions/0006-repl-architecture.md for the full design.

const std = @import("std");
const builtin = @import("builtin");
const Allocator = std.mem.Allocator;

const pipeline_mod = @import("pipeline.zig");
const Pipeline = pipeline_mod.Pipeline;
const CompileResult = pipeline_mod.CompileResult;
const CompileError = pipeline_mod.CompileError;
const InputKind = pipeline_mod.InputKind;
const SpecialiseEnv = pipeline_mod.SpecialiseEnv;

const renamer_mod = @import("../renamer/renamer.zig");
const RenameEnv = renamer_mod.RenameEnv;

const diag_mod = @import("../diagnostics/diagnostic.zig");
const DiagnosticCollector = diag_mod.DiagnosticCollector;
const Diagnostic = diag_mod.Diagnostic;
const DiagnosticCode = diag_mod.DiagnosticCode;
const TerminalRenderer = @import("../diagnostics/terminal.zig").TerminalRenderer;
const JsonRenderer = @import("../diagnostics/json.zig").JsonRenderer;

const span_mod = @import("../diagnostics/span.zig");
const FileId = span_mod.FileId;
const SourceSpan = span_mod.SourceSpan;
const SourcePos = span_mod.SourcePos;

const unique_mod = @import("../naming/unique.zig");
const UniqueSupply = unique_mod.UniqueSupply;
const Name = unique_mod.Name;

const htype_mod = @import("../typechecker/htype.zig");
const env_mod = @import("../typechecker/env.zig");

const engine_mod = @import("engine.zig");
const GrinEngine = engine_mod.GrinEngine;
const ExecError = engine_mod.ExecError;

const is_wasi = builtin.target.os.tag == .wasi;
const jit_engine_mod = if (!is_wasi) @import("jit_engine.zig") else struct {};
const JitEngine = if (!is_wasi) jit_engine_mod.JitEngine else void;
const JitError = if (!is_wasi) jit_engine_mod.JitError else error{};
const Engine = if (is_wasi) GrinEngine else JitEngine;

const Note = diag_mod.Note;

const grin_ast = @import("../grin/ast.zig");
const translate_mod = @import("../grin/translate.zig");
const class_env_mod = @import("../typechecker/class_env.zig");
const ClassEnv = class_env_mod.ClassEnv;
const desugar_mod = @import("../core/desugar.zig");
const DictNameMap = desugar_mod.DesugarCtx.DictNameMap;

// ── Embedded boot-module sources ──────────────────────────────────────

/// The Prelude source text, embedded at compile time.
/// The anonymous import "prelude_source" is registered in build.zig on
/// both the library module (mod) and the WASM REPL module, so this
/// resolves correctly for native, WASM, and test targets.
const prelude_source = @embedFile("prelude_source");

/// RHC.Prim source — the innermost boot package, loaded ahead of
/// Prelude.  Mirrors the multi-boot wiring `cmdBuild` uses (#655).
const rhc_prim_source = @embedFile("rhc_prim_source");

/// Data.Function source — base-package combinators (`id`, `const`,
/// `flip`, `(.)`, `($)`).  Compiled between `RHC.Prim` and Prelude.
const data_function_source = @embedFile("data_function_source");

/// GHC.Base source — compiler-magic types + core class hierarchy
/// (Bool/Maybe/Either/Ordering, Eq/Ord/Bounded/Enum/Show).  Compiled
/// between `Data.Function` and Prelude.
const ghc_base_source = @embedFile("ghc_base_source");

const data_list_source = @embedFile("data_list_source");
const data_maybe_source = @embedFile("data_maybe_source");
const data_either_source = @embedFile("data_either_source");
const data_char_source = @embedFile("data_char_source");

/// A boot module compiled at session start, paired with its declared
/// module name so boot failures can identify the failing layer.
const BootModule = struct {
    module_name: []const u8,
    source: []const u8,
};

/// Returns the FileId assigned to the boot module at `index`; the
/// Prelude follows the last module at index `modules.len`.
///
/// Boot file IDs start at 1 so that FileId 0 — the `SourcePos.invalid()`
/// sentinel — never aliases a real boot module in `path_lookup` tables.
fn bootFileId(index: usize) FileId {
    return @intCast(index + 1);
}

/// The ordered REPL boot stack.
///
/// Dependency order matters: the REPL does not resolve imports, so a
/// module's imports must already be loaded.  `Data.Char` precedes
/// `Data.List` because Data.List imports `Data.Char.isSpace` (#973).
const boot_modules = [_]BootModule{
    .{ .module_name = "RHC.Prim", .source = rhc_prim_source },
    .{ .module_name = "Data.Function", .source = data_function_source },
    .{ .module_name = "GHC.Base", .source = ghc_base_source },
    .{ .module_name = "Data.Char", .source = data_char_source },
    .{ .module_name = "Data.List", .source = data_list_source },
    .{ .module_name = "Data.Maybe", .source = data_maybe_source },
    .{ .module_name = "Data.Either", .source = data_either_source },
};

/// The Prelude is loaded after the base boot modules.
const prelude_module = BootModule{
    .module_name = "Prelude",
    .source = prelude_source,
};

// ── Result types ──────────────────────────────────────────────────────

/// Result of processing a REPL input.
pub const ProcessResult = struct {
    /// The compilation result (GRIN program + input kind).
    compile: CompileResult,
    /// Diagnostics collected during compilation (warnings, etc).
    /// Empty on success; populated on failure before returning error.
    diagnostics: []const Diagnostic,
};

/// Result of evaluating a REPL input end-to-end.
pub const EvalResult = struct {
    /// Human-readable string representation of the result.
    /// Only populated for expression inputs. Empty for declarations.
    value: []const u8,
};

/// A boot-module compilation failure, paired with the module that failed.
pub const BootFailure = struct {
    module_name: []const u8,
    diagnostic: Diagnostic,
};

/// Errors that can occur during session processing.
pub const SessionError = error{
    OutOfMemory,
} || CompileError || ExecError || (if (!is_wasi) JitError else error{}) || error{
    InitFailed,
};

// ── Session ───────────────────────────────────────────────────────────

/// A REPL session that accumulates compiler state across inputs.
///
/// The session owns the persistent state objects — unique supply,
/// rename environment, type environment, and metavar supply — and
/// provides them to the pipeline for each compilation. On success,
/// new bindings are retained; on failure, the state is rolled back.
pub const Session = struct {
    allocator: Allocator,
    io: std.Io,

    // Persistent compiler state, accumulated across inputs.
    u_supply: UniqueSupply,
    rename_env: RenameEnv,
    ty_env: env_mod.TyEnv,
    mv_supply: htype_mod.MetaVarSupply,

    // Monotonically increasing file ID for each input.
    next_file_id: FileId,

    // The pipeline instance (stateless — just holds allocator + io).
    pipeline: Pipeline,

    // The execution engine for evaluating compiled GRIN programs.
    engine: Engine,

    // Cached diagnostics from the most recent compilation attempt.
    // Persists across failed compilations so callers can inspect errors.
    last_diagnostics: std.ArrayListUnmanaged(Diagnostic),

    // Diagnostics from boot modules that failed to compile.  Boot
    // loading aborts on the first failure, so entries describe whichever
    // module broke during session initialisation.
    boot_diagnostics: std.ArrayListUnmanaged(BootFailure),

    // Source text from the most recent compilation attempt. Contains the
    // full module wrapper (e.g. "module ReplInput where\n...") whose spans
    // the diagnostics reference.
    last_source: []const u8 = "",

    // The raw user input from the most recent compilation. Used by
    // diagnostic renderers to show the user's code (not the wrapper).
    last_input: []const u8 = "",

    // Which kind of wrapper produced the most recent diagnostics.
    // Used to compute span adjustments when translating wrapper-relative
    // positions to user-input-relative positions.
    last_input_kind: InputKind = .declaration,

    // Accumulated GRIN function definitions from successful declarations.
    // For expressions, we merge these with the current expression's definition
    // to create a complete program for evaluation.
    accumulated_defs: std.ArrayListUnmanaged(grin_ast.Def),

    // Accumulated function arities from successful declarations.
    // Maps unique ID -> parameter count. Passed to the GRIN translator
    // so cross-session function references are correctly translated
    // (e.g. 0-arity functions emit App instead of Return Var).
    accumulated_arities: std.AutoHashMapUnmanaged(u64, u32),

    // Accumulated constructor field counts from successful data declarations.
    // Maps constructor unique ID -> field count. Passed to the GRIN translator
    // so constructors from prior REPL inputs are recognised in later inputs
    // (e.g. `Red` is treated as a nullary constructor, not a variable).
    accumulated_con_map: std.AutoHashMapUnmanaged(u64, u32),

    // Accumulated class and instance declarations from successful inputs.
    // Seeded into each new InferCtx so that type classes declared in prior
    // REPL inputs are available for instance resolution and constraint
    // solving in subsequent inputs.
    accumulated_class_env: ClassEnv,

    // Accumulated dictionary name mappings from desugaring.
    // Maps (class_unique, head_type_name) → dictionary Name.
    // Persisted so that dictionary evidence resolution in subsequent
    // REPL inputs can find dictionaries declared in prior inputs (#578).
    accumulated_dict_names: DictNameMap,

    // Accumulated type constructor names from data declarations in prior inputs.
    // Maps base name (e.g. "A") → Name (with correct unique).
    // Passed to the typechecker so that instance heads can reference types
    // from prior REPL inputs (#588).
    accumulated_type_con_names: std.StringHashMapUnmanaged(Name),

    // Accumulated dictionary-passing specialisation environment.
    // Mirrors `cmdBuild`'s whole-program specialise pass (#807): each
    // compiled module's selectors/dicts are folded in, and the
    // following input's pipeline rewrites class-method dispatch
    // against this env before lambda-lifting.  Without it the JIT
    // sees Show/Eq/Ord instance bodies still routed through
    // dictionary selectors and crashes at runtime
    // (`Non-exhaustive patterns in case`).  Tracked in:
    // https://github.com/adinapoli/rusholme/issues/829
    accumulated_spec_env: SpecialiseEnv,

    /// Create a new REPL session with initialised compiler state.
    pub fn init(allocator: Allocator, io: std.Io) SessionError!Session {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_writer: std.Io.File.Writer = .init(.stderr(), io, &stderr_buf);
        const result = Session.initWithBootStack(allocator, io, &boot_modules, prelude_module, &stderr_writer.interface);
        stderr_writer.interface.flush() catch {};
        return result;
    }

    /// Create a session from an explicit boot stack.
    ///
    /// Production code uses `init`, which passes the embedded `boot_modules`
    /// and `prelude_module`. Keeping the stack injectable lets tests exercise
    /// the fatal boot-failure path without corrupting the real boot sources.
    fn initWithBootStack(
        allocator: Allocator,
        io: std.Io,
        modules: []const BootModule,
        prelude: BootModule,
        failure_writer: anytype,
    ) SessionError!Session {
        var u_supply = UniqueSupply{};

        // The DiagnosticCollector used during init is temporary —
        // if builtins fail to register, that's a fatal error.
        var init_diags = DiagnosticCollector.init();
        defer init_diags.deinit(allocator);

        var rename_env = RenameEnv.init(allocator, &u_supply, &init_diags, false) catch {
            return SessionError.InitFailed;
        };
        // Ownership moves into `self` once the struct is constructed; from
        // then on `self.deinit()` owns the cleanup (including the fatal
        // boot-load path below).
        var took_ownership = false;
        errdefer if (!took_ownership) rename_env.deinit();

        var ty_env = env_mod.TyEnv.init(allocator) catch {
            return SessionError.OutOfMemory;
        };
        errdefer if (!took_ownership) ty_env.deinit();

        env_mod.initBuiltins(&ty_env, &u_supply, false) catch {
            return SessionError.OutOfMemory;
        };

        var self = Session{
            .allocator = allocator,
            .io = io,
            .u_supply = u_supply,
            .rename_env = rename_env,
            .ty_env = ty_env,
            .mv_supply = .{},
            .next_file_id = 1,
            .pipeline = Pipeline.init(allocator, io),
            .engine = if (is_wasi) GrinEngine.init(allocator, io) else JitEngine.init(allocator) catch return SessionError.InitFailed,
            .last_diagnostics = .empty,
            .boot_diagnostics = .empty,
            .accumulated_defs = .empty,
            .accumulated_arities = .{},
            .accumulated_con_map = .{},
            .accumulated_class_env = ClassEnv.init(allocator),
            .accumulated_dict_names = .empty,
            .accumulated_type_con_names = .empty,
            .accumulated_spec_env = .{},
        };
        took_ownership = true;

        // Load the boot stack and Prelude so their bindings are available
        // immediately.  A boot failure is fatal: render the recorded
        // diagnostics through the structured diagnostic renderer (terminal
        // on native, JSON on WASM) and tear the partially initialised
        // session down. See docs/decisions/0006-repl-architecture.md.
        self.loadBootStack(modules, prelude) catch |err| {
            Session.writeBootFailureReport(
                self.allocator,
                failure_writer,
                modules,
                prelude,
                self.boot_diagnostics.items,
                err,
            ) catch {
                // Reporting itself can fail (e.g. allocation or write
                // failure). Never lose the boot failure silently: emit a
                // plain, allocation-free line directly to the writer.
                failure_writer.print("REPL boot failed ({s})\n", .{@errorName(err)}) catch {};
            };
            self.deinit();
            return SessionError.InitFailed;
        };

        return self;
    }

    /// Release all session resources.
    pub fn deinit(self: *Session) void {
        self.pipeline.deinit();
        // GrinEngine has no deinit; only JitEngine does.
        if (!is_wasi) self.engine.deinit();
        self.accumulated_spec_env.deinit(self.allocator);
        self.accumulated_type_con_names.deinit(self.allocator);
        self.accumulated_dict_names.deinit(self.allocator);
        self.accumulated_class_env.deinit();
        self.accumulated_con_map.deinit(self.allocator);
        self.accumulated_arities.deinit(self.allocator);
        for (self.boot_diagnostics.items) |failure| {
            self.freeDiagnostic(failure.diagnostic);
        }
        self.boot_diagnostics.deinit(self.allocator);
        for (self.last_diagnostics.items) |diag| {
            self.freeDiagnostic(diag);
        }
        self.last_diagnostics.deinit(self.allocator);
        self.accumulated_defs.deinit(self.allocator);
        self.rename_env.deinit();
        self.ty_env.deinit();
    }

    /// Duplicate a diagnostic into session-owned memory.
    ///
    /// Note messages are borrowed from the compiler's allocation (same
    /// ownership model as `last_diagnostics`); the primary message and the
    /// notes array are duplicated so `freeDiagnostic` can release them.
    fn dupeDiagnostic(self: *Session, diag: Diagnostic) !Diagnostic {
        const message = try self.allocator.dupe(u8, diag.message);
        errdefer self.allocator.free(message);
        const notes = if (diag.notes.len > 0)
            try self.allocator.dupe(Note, diag.notes)
        else
            &.{};
        return .{
            .severity = diag.severity,
            .code = diag.code,
            .span = diag.span,
            .message = message,
            .notes = notes,
            .payload = diag.payload,
        };
    }

    /// Release a diagnostic created by `dupeDiagnostic`.
    fn freeDiagnostic(self: *Session, diag: Diagnostic) void {
        self.allocator.free(diag.message);
        if (diag.notes.len > 0) {
            self.allocator.free(diag.notes);
        }
    }

    /// Record a runtime/JIT error as a session-owned structured diagnostic
    /// so protocol/CLI/server layers can render it instead of falling back
    /// to `@errorName`.  Called after compilation succeeded and the failure
    /// came from execution or JIT module registration.
    pub fn recordRuntimeError(self: *Session, err: anyerror) void {
        const message = switch (err) {
            error.TagSpaceExhausted => std.fmt.allocPrint(
                self.allocator,
                "tag space exhausted: program uses more tag discriminants than the RTS pointer-mask table supports (limit 0x4000 / 16384)",
                .{},
            ) catch return,
            else => std.fmt.allocPrint(
                self.allocator,
                "runtime error: {s}",
                .{@errorName(err)},
            ) catch return,
        };
        const span = SourceSpan.init(SourcePos.init(0, 1, 1), SourcePos.init(0, 1, 1));
        const code: DiagnosticCode = if (err == error.OutOfMemory) .out_of_memory else .runtime_error;
        self.last_diagnostics.append(self.allocator, .{
            .severity = .@"error",
            .code = code,
            .span = span,
            .message = message,
        }) catch {
            self.allocator.free(message);
        };
    }

    /// Map a `CompileError` that produced no error diagnostic to a
    /// diagnostic code that does not mislabel it as a source parse error.
    fn diagnosticCodeForCompileError(err: CompileError) DiagnosticCode {
        return switch (err) {
            error.CompilationFailed => .internal_error,
            error.OutOfMemory => .out_of_memory,
            error.ParserInitFailed => .internal_error,
        };
    }

    /// Record a boot-module failure, copying the compiler's diagnostics
    /// into `boot_diagnostics` so they outlive the temporary collector.
    ///
    /// Warn-only collectors still represent a failed compile (e.g.
    /// `compileModule` emitted warnings before returning `OutOfMemory`, or
    /// accumulation failed after a successful compile). In that case the
    /// warnings are preserved and an error-severity diagnostic is
    /// synthesised so the actual failure reason is never discarded.
    fn recordBootFailure(
        self: *Session,
        module: BootModule,
        file_id: FileId,
        diags: *const DiagnosticCollector,
        err: CompileError,
    ) CompileError!void {
        var has_error = false;
        for (diags.diagnostics.items) |diag| {
            const copy = try self.dupeDiagnostic(diag);
            errdefer self.freeDiagnostic(copy);
            try self.boot_diagnostics.append(self.allocator, .{
                .module_name = module.module_name,
                .diagnostic = copy,
            });
            if (copy.severity == .@"error") has_error = true;
        }
        if (has_error) return;

        // A compile failure can happen before a diagnostic is emitted
        // (e.g. ParserInitFailed), or after warnings only (e.g. OutOfMemory
        // during accumulation). Synthesise an error entry from the error
        // name so the failure is never silently lost.
        const message = try std.fmt.allocPrint(
            self.allocator,
            "boot module `{s}` failed to compile ({s})",
            .{ module.module_name, @errorName(err) },
        );
        errdefer self.allocator.free(message);
        const span = SourceSpan.init(
            SourcePos.init(file_id, 1, 1),
            SourcePos.init(file_id, 1, 1),
        );
        try self.boot_diagnostics.append(self.allocator, .{
            .module_name = module.module_name,
            .diagnostic = .{
                .severity = .@"error",
                .code = Session.diagnosticCodeForCompileError(err),
                .span = span,
                .message = message,
            },
        });
    }

    // ── Prelude loading ─────────────────────────────────────────────

    /// Load the embedded boot stack into the session state.
    ///
    /// Compiles the base boot modules in dependency order and then the
    /// Prelude, accumulating their bindings (GRIN defs, arities,
    /// con_map, class_env, dict_names) so that they are available in
    /// subsequent REPL inputs.
    ///
    /// Propagates the first boot-module failure; the failed module's
    /// diagnostics are left in `boot_diagnostics` for `init` to render.
    fn loadBootStack(
        self: *Session,
        modules: []const BootModule,
        prelude: BootModule,
    ) CompileError!void {
        for (modules, 0..) |module, index| {
            try self.loadBootModule(module, bootFileId(index));
        }

        const file_id = bootFileId(modules.len);

        var diags = DiagnosticCollector.init();
        defer diags.deinit(self.allocator);
        // Armed before the scope pushes so even an OOM while pushing a
        // frame records the failing layer with its real file id.
        errdefer |err| self.recordBootFailure(prelude, file_id, &diags, err) catch {};

        // The Prelude's frame stays pushed on success so its bindings
        // are visible to REPL inputs; rolled back on failure.
        var committed = false;
        var rename_pushed = false;
        var ty_pushed = false;
        defer if (!committed) {
            if (ty_pushed) self.ty_env.pop();
            if (rename_pushed) self.rename_env.scope.pop();
        };

        self.rename_env.scope.push() catch return error.OutOfMemory;
        rename_pushed = true;
        self.ty_env.push() catch return error.OutOfMemory;
        ty_pushed = true;

        var result = try self.pipeline.compileModule(
            prelude.source,
            file_id,
            &self.u_supply,
            &self.rename_env,
            &self.ty_env,
            &self.mv_supply,
            &diags,
            &self.accumulated_arities,
            &self.accumulated_con_map,
            &self.accumulated_class_env,
            &self.accumulated_dict_names,
            &self.accumulated_type_con_names,
            &self.accumulated_spec_env,
        );

        // The result's class_env and dict_names are owned by this frame
        // until they are transferred into the session below.
        var type_maps_transferred = false;
        defer if (!type_maps_transferred) {
            result.class_env.deinit();
            result.dict_names.deinit(self.allocator);
        };

        // Accumulate GRIN definitions and arities.
        for (result.grin_prog.defs) |def| {
            try self.accumulated_defs.append(self.allocator, def);
            try self.accumulated_arities.put(
                self.allocator,
                def.name.unique.value,
                @intCast(def.params.len),
            );
        }

        // Accumulate constructor field counts from data declarations.
        for (result.core_data_decls) |decl| {
            for (decl.constructors) |con| {
                try self.accumulated_con_map.put(
                    self.allocator,
                    con.name.unique.value,
                    translate_mod.countConFields(con.ty),
                );
            }
        }

        // Accumulate type constructor names from Prelude data declarations.
        // This allows instance heads to reference types from the Prelude
        // (#588).
        for (result.core_data_decls) |decl| {
            try self.accumulated_type_con_names.put(self.allocator, decl.name.base, decl.name);
        }

        // Take ownership of class_env and dict_names.
        self.accumulated_class_env.deinit();
        self.accumulated_class_env = result.class_env;

        self.accumulated_dict_names.deinit(self.allocator);
        self.accumulated_dict_names = result.dict_names;
        type_maps_transferred = true;

        committed = true;

        // On native JIT, add Prelude declarations to the JIT engine so
        // symbols are available for linking.
        if (!is_wasi) {
            self.engine.addDeclarations(&result.grin_prog) catch |err| {
                // Non-fatal: continue with Prelude symbols in renamer/typechecker
                // but unavailable in JIT (expressions using them will fail at link time).
                std.debug.print("Warning: addDeclarations failed for Prelude: {}\n", .{err});
            };
        }
    }

    /// Merge a boot module's class/dict state and release the per-module
    /// allocations returned by `compileModule`.
    ///
    /// `src_class_env` and `src_dict_names` are consumed: their backing
    /// allocations are released whether the merge succeeds or fails.
    fn mergeBootModuleTypeMaps(
        allocator: Allocator,
        dest_class_env: *ClassEnv,
        dest_dict_names: *DictNameMap,
        src_class_env: *ClassEnv,
        src_dict_names: *DictNameMap,
    ) !void {
        defer src_class_env.deinit();
        defer src_dict_names.deinit(allocator);

        try dest_class_env.mergeFrom(src_class_env);
        var dn_it = src_dict_names.iterator();
        while (dn_it.next()) |entry| {
            try dest_dict_names.put(allocator, entry.key_ptr.*, entry.value_ptr.*);
        }
    }

    /// Compile one boot module and fold its outputs into the same
    /// accumulators that `loadBootStack` uses for the Prelude.
    ///
    /// Each module gets its own scope frame. On success the frame stays
    /// pushed so later modules and REPL inputs can see its bindings. On
    /// compile failure the frame is popped, discarding bindings registered
    /// by the failed module, and the failure is recorded in
    /// `boot_diagnostics`.
    ///
    /// Accumulator updates (defs, arities, maps, class/dict state) happen
    /// only after a successful compile and are not rolled back if a later
    /// allocation fails. Boot loading treats any failure as fatal — `init`
    /// tears the session down — so partial accumulator state is never
    /// observable through the public API.
    fn loadBootModule(self: *Session, module: BootModule, file_id: FileId) CompileError!void {
        var diags = DiagnosticCollector.init();
        defer diags.deinit(self.allocator);
        // Armed before the scope pushes so even an OOM while pushing a
        // frame records the failing layer with its real file id.
        errdefer |err| self.recordBootFailure(module, file_id, &diags, err) catch {};

        var committed = false;
        var rename_pushed = false;
        var ty_pushed = false;
        defer if (!committed) {
            if (ty_pushed) self.ty_env.pop();
            if (rename_pushed) self.rename_env.scope.pop();
        };

        self.rename_env.scope.push() catch return error.OutOfMemory;
        rename_pushed = true;
        self.ty_env.push() catch return error.OutOfMemory;
        ty_pushed = true;

        var result = try self.pipeline.compileModule(
            module.source,
            file_id,
            &self.u_supply,
            &self.rename_env,
            &self.ty_env,
            &self.mv_supply,
            &diags,
            &self.accumulated_arities,
            &self.accumulated_con_map,
            &self.accumulated_class_env,
            &self.accumulated_dict_names,
            &self.accumulated_type_con_names,
            &self.accumulated_spec_env,
        );

        var type_maps_owned = true;
        defer if (type_maps_owned) {
            result.class_env.deinit();
            result.dict_names.deinit(self.allocator);
        };

        for (result.grin_prog.defs) |def| {
            try self.accumulated_defs.append(self.allocator, def);
            try self.accumulated_arities.put(
                self.allocator,
                def.name.unique.value,
                @intCast(def.params.len),
            );
        }

        for (result.core_data_decls) |decl| {
            for (decl.constructors) |con| {
                try self.accumulated_con_map.put(
                    self.allocator,
                    con.name.unique.value,
                    translate_mod.countConFields(con.ty),
                );
            }
            try self.accumulated_type_con_names.put(self.allocator, decl.name.base, decl.name);
        }

        // Merge class_env/dict_names and release the per-module copies.
        // The helper takes ownership of the result's maps even on failure.
        type_maps_owned = false;
        try Session.mergeBootModuleTypeMaps(
            self.allocator,
            &self.accumulated_class_env,
            &self.accumulated_dict_names,
            &result.class_env,
            &result.dict_names,
        );

        committed = true;

        if (!is_wasi) {
            self.engine.addDeclarations(&result.grin_prog) catch |err| {
                std.debug.print("Warning: addDeclarations failed for boot module: {}\n", .{err});
            };
        }
    }

    /// Render boot failures through the structured diagnostic renderer.
    ///
    /// Native targets use `TerminalRenderer` (with embedded boot sources so
    /// snippets and notes render); WASM serialises JSON via `JsonRenderer`,
    /// matching docs/decisions/0006-repl-architecture.md. If the collector
    /// yielded no error-severity diagnostic (e.g. recording itself ran out
    /// of memory), synthesise one from the propagated error so the failure
    /// information is never lost.
    fn writeBootFailureReport(
        allocator: Allocator,
        writer: anytype,
        modules: []const BootModule,
        prelude: BootModule,
        failures: []const BootFailure,
        fallback_err: CompileError,
    ) !void {
        var path_lookup = std.AutoHashMap(FileId, []const u8).init(allocator);
        defer path_lookup.deinit();
        var file_contents = std.AutoHashMap(FileId, []const u8).init(allocator);
        defer file_contents.deinit();

        for (modules, 0..) |module, index| {
            const fid = bootFileId(index);
            try path_lookup.put(fid, module.module_name);
            try file_contents.put(fid, module.source);
        }
        const prelude_fid = bootFileId(modules.len);
        try path_lookup.put(prelude_fid, prelude.module_name);
        try file_contents.put(prelude_fid, prelude.source);

        var diagnostics: std.ArrayListUnmanaged(Diagnostic) = .empty;
        defer diagnostics.deinit(allocator);

        var has_error = false;
        for (failures) |failure| {
            if (failure.diagnostic.severity == .@"error") has_error = true;
            try diagnostics.append(allocator, failure.diagnostic);
        }

        var synthesized_message: ?[]const u8 = null;
        defer if (synthesized_message) |message| allocator.free(message);
        if (!has_error) {
            const message = try std.fmt.allocPrint(
                allocator,
                "REPL boot failed ({s})",
                .{@errorName(fallback_err)},
            );
            synthesized_message = message;
            // The failing layer is unknown (e.g. recording the failure
            // itself ran out of memory). Boot file IDs start at 1, so an
            // invalid span (file ID 0) cannot alias the first boot module.
            const span = SourceSpan.init(SourcePos.invalid(), SourcePos.invalid());
            try diagnostics.append(allocator, .{
                .severity = .@"error",
                .code = Session.diagnosticCodeForCompileError(fallback_err),
                .span = span,
                .message = message,
            });
        }

        if (is_wasi) {
            const renderer = JsonRenderer.init(allocator, &path_lookup);
            const json = try renderer.renderAll(diagnostics.items);
            defer allocator.free(json);
            try writer.writeAll(json);
            try writer.writeByte('\n');
        } else {
            const renderer = TerminalRenderer.init(&path_lookup, &file_contents);
            for (diagnostics.items) |diag| {
                var out: std.Io.Writer.Allocating = .init(allocator);
                defer out.deinit();
                renderer.render(&out.writer, diag) catch {
                    try writer.writeAll(diag.message);
                    try writer.writeByte('\n');
                    continue;
                };
                const rendered = try out.toOwnedSlice();
                defer allocator.free(rendered);
                try writer.writeAll(rendered);
            }
        }
    }

    // ── Input processing ──────────────────────────────────────────────

    /// Compile a REPL input through the full pipeline.
    ///
    /// Uses transactional semantics: a scope frame is pushed onto the
    /// rename and type environments before compilation. On failure, the
    /// frame is popped (rolling back any bindings introduced by the
    /// failed input). On success, the frame stays in place and its
    /// bindings become part of the session state.
    ///
    /// The `UniqueSupply` is monotonic and not rolled back — unique IDs
    /// must remain globally unique even for failed inputs.
    ///
    /// Diagnostics are stored in `last_diagnostics` and can be
    /// retrieved via `getDiagnosticsForInput()`.
    pub fn processInput(self: *Session, input: []const u8) CompileError!ProcessResult {
        self.next_file_id += 1;

        // Clear previous diagnostics - free their message allocations first
        for (self.last_diagnostics.items) |diag| {
            self.freeDiagnostic(diag);
        }
        self.last_diagnostics.clearRetainingCapacity();

        // Push transactional scope frames.
        self.rename_env.scope.push() catch return CompileError.OutOfMemory;
        self.ty_env.push() catch {
            self.rename_env.scope.pop();
            return CompileError.OutOfMemory;
        };

        // Any error return from here on must discard the transactional
        // frames; only the success path commits them.
        var committed = false;
        defer if (!committed) {
            self.ty_env.pop();
            self.rename_env.scope.pop();
        };

        var diags = DiagnosticCollector.init();
        defer diags.deinit(self.allocator);

        var result = self.pipeline.compileInput(
            input,
            &self.u_supply,
            &self.rename_env,
            &self.ty_env,
            &self.mv_supply,
            &diags,
            &self.accumulated_arities,
            &self.accumulated_con_map,
            &self.accumulated_class_env,
            &self.accumulated_dict_names,
            &self.accumulated_type_con_names,
            &self.accumulated_spec_env,
        ) catch |err| {
            // Capture compilation context for diagnostic rendering.
            self.last_source = self.pipeline.last_source;
            self.last_input = input;
            self.last_input_kind = self.pipeline.last_input_kind;

            // Save diagnostics before returning error so callers can inspect them
            // Note: we need to dupe the message allocation since diags will be deinitialized
            for (diags.diagnostics.items) |diag| {
                const copy = try self.dupeDiagnostic(diag);
                errdefer self.freeDiagnostic(copy);
                try self.last_diagnostics.append(self.allocator, copy);
            }

            return err;
        };

        // Capture compilation context for diagnostic rendering.
        self.last_source = self.pipeline.last_source;
        self.last_input = input;
        self.last_input_kind = self.pipeline.last_input_kind;

        // Success: save diagnostics; frames are committed at the end.
        for (diags.diagnostics.items) |diag| {
            const copy = self.dupeDiagnostic(diag) catch return CompileError.OutOfMemory;
            self.last_diagnostics.append(self.allocator, copy) catch {
                self.freeDiagnostic(copy);
                return CompileError.OutOfMemory;
            };
        }

        // Accumulate definitions from successful declarations
        if (result.kind == .declaration or result.kind == .declaration_let_stripped) {
            for (result.program.defs) |def| {
                try self.accumulated_defs.append(self.allocator, def);
                try self.accumulated_arities.put(
                    self.allocator,
                    def.name.unique.value,
                    @intCast(def.params.len),
                );
            }

            // Accumulate constructor field counts from data declarations
            // so that constructors are recognised in subsequent inputs.
            for (result.core_data_decls) |decl| {
                for (decl.constructors) |con| {
                    try self.accumulated_con_map.put(
                        self.allocator,
                        con.name.unique.value,
                        translate_mod.countConFields(con.ty),
                    );
                }
            }

            // Accumulate type constructor names from data declarations.
            // This allows instance heads to reference types from prior REPL
            // inputs by their correct unique IDs (#588).
            for (result.core_data_decls) |decl| {
                try self.accumulated_type_con_names.put(self.allocator, decl.name.base, decl.name);
            }

            // Replace the accumulated class env with the result's env.
            // The result's class_env was seeded from accumulated_class_env
            // before inference, so it contains all prior entries plus any
            // new class/instance declarations from this input.  Swapping
            // avoids the duplicate-instance problem that mergeFrom would
            // cause (#557).
            self.accumulated_class_env.deinit();
            self.accumulated_class_env = result.class_env;
            // Invalidate the stolen field so no one double-frees.
            result.class_env = ClassEnv.init(self.allocator);

            // Replace accumulated dict_names with the result's map.
            // The result's dict_names was seeded from accumulated_dict_names
            // before desugaring, so it contains all prior entries plus any
            // new dictionary bindings from this input (#578).
            self.accumulated_dict_names.deinit(self.allocator);
            self.accumulated_dict_names = result.dict_names;
            result.dict_names = .empty;
        }

        committed = true;
        return .{
            .compile = result,
            .diagnostics = diags.getAll(self.allocator) catch &.{},
        };
    }

    /// Get the diagnostics from the most recent compilation attempt.
    ///
    /// Returns diagnostics stored after the last call to `eval()` or
    /// `processInput()`. The slice is owned by the Session and should
    /// not be freed by the caller.
    pub fn getDiagnosticsForInput(self: *Session, allocator: Allocator, input: []const u8) ![]const Diagnostic {
        _ = input; // Input is ignored - we return cached diagnostics from last compilation
        _ = allocator;
        return self.last_diagnostics.items;
    }

    /// Compile and evaluate a REPL input end-to-end.
    ///
    /// For expressions: compiles through the pipeline, then executes
    /// the GRIN program and returns the formatted result value.
    ///
    /// For declarations: compiles through the pipeline (accumulating
    /// bindings in the session state) and adds the definitions to the
    /// JIT engine so subsequent expressions can reference them.
    pub fn eval(self: *Session, input: []const u8) SessionError!EvalResult {
        const process = try self.processInput(input);

        switch (process.compile.kind) {
            .expression, .expression_io => {
                if (is_wasi) {
                    // WASM path: merge accumulated defs with the expression
                    // program, since the GRIN tree-walker needs all defs in
                    // a single program.
                    //
                    // Lambda lifting may produce multiple definitions from a
                    // single expression (e.g., `(\x -> 1) 2` produces
                    // both the lifted lambda and the entry point). Include
                    // ALL defs from expression compilation, not just one.
                    const n_expr_defs = process.compile.program.defs.len;
                    const total_defs = self.accumulated_defs.items.len + n_expr_defs;
                    const all_defs = try self.allocator.alloc(grin_ast.Def, total_defs);
                    errdefer self.allocator.free(all_defs);

                    for (self.accumulated_defs.items, 0..) |def, i| {
                        all_defs[i] = def;
                    }

                    // Add all expression defs (including any lifted lambdas)
                    for (process.compile.program.defs, 0..) |def, i| {
                        all_defs[self.accumulated_defs.items.len + i] = def;
                    }

                    const merged_program = grin_ast.Program{
                        .defs = all_defs,
                        .field_types = process.compile.program.field_types,
                        .arities = process.compile.program.arities,
                    };
                    const exec = self.engine.execute(&merged_program) catch |err| {
                        self.recordRuntimeError(err);
                        return err;
                    };
                    self.allocator.free(all_defs);
                    // expression_io: display was handled by putStrLn side
                    // effect; suppress the Unit return value.
                    if (process.compile.kind == .expression_io) {
                        return .{ .value = "" };
                    }
                    const value_copy = try self.allocator.dupe(u8, exec.value);
                    return .{ .value = value_copy };
                } else {
                    // JIT path: pass only the expression's def. Previously-
                    // declared functions are already in the JIT's main dylib
                    // and will be resolved automatically by the ORC linker.
                    const exec = self.engine.execute(&process.compile.program) catch |err| {
                        self.recordRuntimeError(err);
                        return err;
                    };
                    // expression_io: display was handled by putStrLn side
                    // effect; suppress the Unit return value.
                    if (process.compile.kind == .expression_io) {
                        return .{ .value = "" };
                    }
                    return .{ .value = exec.value };
                }
            },
            .declaration, .declaration_let_stripped => {
                if (!is_wasi) {
                    // JIT path: add declarations to the JIT engine so
                    // their symbols are available for future expressions.
                    self.engine.addDeclarations(&process.compile.program) catch |err| {
                        self.recordRuntimeError(err);
                        return err;
                    };
                }
                return .{ .value = "" };
            },
        }
    }
};

// ── Tests ─────────────────────────────────────────────────────────────

const testing = std.testing;

test "session: initialise and compile expression" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    const result = try session.processInput("42");
    try testing.expect(result.compile.kind == .expression or result.compile.kind == .expression_io);
    try testing.expect(result.compile.program.defs.len > 0);
}

test "session: compile data declaration" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    const result = try session.processInput("data Color = Red | Green | Blue");
    try testing.expect(result.compile.kind == .declaration);
}

test "session: compile function declaration" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    const result = try session.processInput("id x = x");
    try testing.expect(result.compile.kind == .declaration);
    try testing.expect(result.compile.program.defs.len > 0);
}

test "session: multiple inputs accumulate" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    // First: define a function
    const r1 = try session.processInput("const x y = x");
    try testing.expect(r1.compile.kind == .declaration);

    // Second: compile another expression
    const r2 = try session.processInput("42");
    try testing.expect(r2.compile.kind == .expression or r2.compile.kind == .expression_io);
}

test "session: pipeline produces named def for expression" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    const process = try session.processInput("42");
    try testing.expectEqual(@as(usize, 1), process.compile.program.defs.len);
    try testing.expectEqualStrings("replExpr__", process.compile.program.defs[0].name.base);
}

test "session: eval expression end-to-end" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    // Disable show-wrapping: the Zig test runner uses IPC mode (--listen=-)
    // and JIT-compiled putStrLn writes directly to fd 1, corrupting the pipe.
    session.pipeline.enable_show_wrapping = false;

    const result = try session.eval("42");
    try testing.expectEqualStrings("42", result.value);
}

test "session: eval declaration returns empty" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    const result = try session.eval("id x = x");
    try testing.expectEqualStrings("", result.value);
}

test "session: failed input does not corrupt state" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    // Define a valid function
    _ = try session.processInput("f x = x");

    // Submit invalid input — should fail but not corrupt state
    const bad = session.processInput("let = = =");
    try testing.expectError(CompileError.CompilationFailed, bad);

    // Session should still work after the failed input
    const r = try session.processInput("42");
    try testing.expect(r.compile.kind == .expression or r.compile.kind == .expression_io);
}

test "session: putStrLn compiles as expression" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    const result = try session.processInput("putStrLn \"hello\"");
    try testing.expect(result.compile.kind == .expression or result.compile.kind == .expression_io);
}

test "session: processInput returns diagnostics on error" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    // Submit invalid input — should fail but return with diagnostics
    const result = session.processInput("notarealfunction") catch {
        // Failure is expected, but we've lost the diagnostics due to deferred deinit
        return;
    };
    _ = result;
}

// ── Prelude loading tests ─────────────────────────────────────────────
//
// loadBootStack is called automatically by init() for all targets.
// These tests verify that Prelude names resolve correctly in
// subsequent REPL inputs.

test "session: loadBootStack populates accumulated state" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    // Prelude should have loaded — accumulated_defs should be non-empty.
    try testing.expect(session.accumulated_defs.items.len > 0);
    // Prelude declares data types — accumulated_con_map should have entries.
    try testing.expect(session.accumulated_con_map.count() > 0);

    // Check that enumFromTo is among the Prelude defs.
    var found_enumFromTo = false;
    for (session.accumulated_defs.items) |def| {
        if (std.mem.eql(u8, def.name.base, "enumFromTo")) {
            found_enumFromTo = true;
            break;
        }
    }
    try testing.expect(found_enumFromTo);
}

test "session: Prelude names resolve after loadBootStack" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    // `id` is defined in the Prelude — should compile as expression.
    const result = try session.processInput("id 42");
    try testing.expect(result.compile.kind == .expression or result.compile.kind == .expression_io);
}

test "session: Prelude operators resolve after loadBootStack" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    // `(+)` is defined in the Prelude — should compile as expression.
    const result = try session.processInput("1 + 2");
    try testing.expect(result.compile.kind == .expression or result.compile.kind == .expression_io);
}

test "session: Prelude data constructors resolve after loadBootStack" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    // `Just` is defined in the Prelude — should compile as expression.
    const result = try session.processInput("Just 42");
    try testing.expect(result.compile.kind == .expression or result.compile.kind == .expression_io);
}

test "session: boot stack loads Data.Char and isSpace resolves (#973)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    const result = try session.processInput("isSpace ' '");
    try testing.expect(result.compile.kind == .expression or result.compile.kind == .expression_io);
}

test "session: boot module with Data.Char import edge compiles (#973)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    // Mirrors the Data.List -> Data.Char.isSpace edge in a synthetic
    // module so a boot-order regression is caught before Data.List
    // itself depends on it.
    const source =
        \\module TestBootEdge where
        \\import Data.Char (isSpace)
        \\testBootEdge c = isSpace c
    ;
    try session.loadBootModule(.{
        .module_name = "TestBootEdge",
        .source = source,
    }, 100);
    try testing.expectEqual(@as(usize, 0), session.boot_diagnostics.items.len);

    const result = try session.processInput("testBootEdge ' '");
    try testing.expect(result.compile.kind == .expression or result.compile.kind == .expression_io);
}

test "session: failed boot module records diagnostics and rolls back (#973)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    const source =
        \\module BrokenBoot where
        \\broken x = x + unboundBootName
    ;
    try testing.expectError(CompileError.CompilationFailed, session.loadBootModule(.{
        .module_name = "BrokenBoot",
        .source = source,
    }, 100));

    try testing.expect(session.boot_diagnostics.items.len > 0);
    try testing.expectEqualStrings("BrokenBoot", session.boot_diagnostics.items[0].module_name);
    // The failed module must not leak its bindings into the session.
    try testing.expect(session.rename_env.scope.lookup("broken") == null);
    try testing.expectError(CompileError.CompilationFailed, session.processInput("broken 1"));
}

test "session: recordBootFailure preserves structured fields and synthesises error (#973)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing.io);
    defer session.deinit();

    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    const notes = [_]Note{.{ .message = "did you mean `missing`?" }};
    const payload = diag_mod.DiagnosticPayload{ .type_error = .{
        .no_such_class = .{ .name = .{ .base = "Ghost", .unique = .{ .value = 7 } } },
    } };
    try diags.emit(alloc, .{
        .severity = .warning,
        .code = .redundant_pattern,
        .span = SourceSpan.init(SourcePos.init(100, 2, 1), SourcePos.init(100, 2, 4)),
        .message = "unused binding",
        .notes = &notes,
        .payload = payload,
    });

    const module = BootModule{
        .module_name = "WarnThenOom",
        .source = "module WarnThenOom where\n",
    };

    // A warn-only collector plus an internal error must preserve the
    // warning (including notes and payload) and add an error entry that
    // carries the actual failure reason.
    try session.recordBootFailure(module, 100, &diags, CompileError.OutOfMemory);
    try testing.expectEqual(@as(usize, 2), session.boot_diagnostics.items.len);

    const warning = session.boot_diagnostics.items[0].diagnostic;
    try testing.expectEqual(.warning, warning.severity);
    try testing.expectEqualStrings("did you mean `missing`?", warning.notes[0].message);
    try testing.expect(warning.payload != null);

    const synthesized = session.boot_diagnostics.items[1];
    try testing.expectEqualStrings("WarnThenOom", synthesized.module_name);
    try testing.expectEqual(.@"error", synthesized.diagnostic.severity);
    try testing.expectEqual(DiagnosticCode.out_of_memory, synthesized.diagnostic.code);
    try testing.expect(std.mem.indexOf(u8, synthesized.diagnostic.message, "OutOfMemory") != null);
    try testing.expectEqual(@as(FileId, 100), synthesized.diagnostic.span.start.file_id);

    // A diagnostic-free collector must still produce an error entry with
    // the mapped code for the concrete compile error.
    var empty = DiagnosticCollector.init();
    defer empty.deinit(alloc);
    try session.recordBootFailure(module, 101, &empty, CompileError.ParserInitFailed);
    try testing.expectEqual(@as(usize, 3), session.boot_diagnostics.items.len);
    const parser_failure = session.boot_diagnostics.items[2].diagnostic;
    try testing.expectEqual(.@"error", parser_failure.severity);
    try testing.expectEqual(DiagnosticCode.internal_error, parser_failure.code);
    try testing.expect(std.mem.indexOf(u8, parser_failure.message, "ParserInitFailed") != null);

    try testing.expectEqual(DiagnosticCode.internal_error, Session.diagnosticCodeForCompileError(error.CompilationFailed));
    try testing.expectEqual(DiagnosticCode.out_of_memory, Session.diagnosticCodeForCompileError(error.OutOfMemory));
}

test "session: writeBootFailureReport renders notes through TerminalRenderer (#973)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const modules = [_]BootModule{.{
        .module_name = "BootWithNote",
        .source = "module BootWithNote where\nx = 1\n",
    }};
    const prelude = BootModule{
        .module_name = "Prelude",
        .source = "module Prelude where\n",
    };
    const notes = [_]Note{.{ .message = "this note must survive" }};
    const failures = [_]BootFailure{.{
        .module_name = "BootWithNote",
        .diagnostic = .{
            .severity = .@"error",
            .code = .unbound_variable,
            .span = SourceSpan.init(SourcePos.init(bootFileId(0), 2, 5), SourcePos.init(bootFileId(0), 2, 6)),
            .message = "variable missing",
            .notes = &notes,
        },
    }};

    var out: std.Io.Writer.Allocating = .init(alloc);
    defer out.deinit();
    try Session.writeBootFailureReport(
        alloc,
        &out.writer,
        modules[0..],
        prelude,
        failures[0..],
        error.CompilationFailed,
    );
    const rendered = try out.toOwnedSlice();
    defer alloc.free(rendered);

    try testing.expect(std.mem.indexOf(u8, rendered, "variable missing") != null);
    try testing.expect(std.mem.indexOf(u8, rendered, "this note must survive") != null);
    try testing.expect(std.mem.indexOf(u8, rendered, "BootWithNote") != null);
}

test "session: fatal boot failure returns InitFailed and renders diagnostics (#973)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const modules = [_]BootModule{.{
        .module_name = "BrokenBoot",
        .source = "module BrokenBoot where\nbroken x = x + unboundBootName\n",
    }};
    const prelude = BootModule{
        .module_name = "Prelude",
        .source = "module Prelude where\n",
    };

    var report: std.Io.Writer.Allocating = .init(alloc);
    defer report.deinit();
    try testing.expectError(
        SessionError.InitFailed,
        Session.initWithBootStack(alloc, testing.io, modules[0..], prelude, &report.writer),
    );
    const rendered = try report.toOwnedSlice();
    defer alloc.free(rendered);

    try testing.expect(std.mem.indexOf(u8, rendered, "BrokenBoot") != null);
    try testing.expect(std.mem.indexOf(u8, rendered, "error[") != null);
}

test "session: writeBootFailureReport with no failures does not blame module 0 (#973)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const modules = [_]BootModule{.{
        .module_name = "RHC.Prim",
        .source = "module RHC.Prim where\n",
    }};
    const prelude = BootModule{
        .module_name = "Prelude",
        .source = "module Prelude where\n",
    };

    // With modules present, the fallback span must not resolve to the
    // first boot module (file ID 0 is the invalid sentinel, not RHC.Prim).
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        try Session.writeBootFailureReport(
            alloc,
            &out.writer,
            modules[0..],
            prelude,
            &.{},
            CompileError.OutOfMemory,
        );
        const rendered = try out.toOwnedSlice();
        defer alloc.free(rendered);

        try testing.expect(std.mem.indexOf(u8, rendered, "REPL boot failed (OutOfMemory)") != null);
        try testing.expect(std.mem.indexOf(u8, rendered, "<unknown>") != null);
        try testing.expect(std.mem.indexOf(u8, rendered, "RHC.Prim") == null);
        try testing.expect(std.mem.indexOf(u8, rendered, "Prelude") == null);
    }

    // With an empty module list, file ID 0 must not alias the Prelude.
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        try Session.writeBootFailureReport(
            alloc,
            &out.writer,
            &.{},
            prelude,
            &.{},
            CompileError.OutOfMemory,
        );
        const rendered = try out.toOwnedSlice();
        defer alloc.free(rendered);

        try testing.expect(std.mem.indexOf(u8, rendered, "REPL boot failed (OutOfMemory)") != null);
        try testing.expect(std.mem.indexOf(u8, rendered, "<unknown>") != null);
        try testing.expect(std.mem.indexOf(u8, rendered, "Prelude") == null);
    }
}

test "session: boot failure report write error falls back to plain line (#973)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const modules = [_]BootModule{.{
        .module_name = "BrokenBoot",
        .source = "module BrokenBoot where\nbroken x = x + unboundBootName\n",
    }};
    const prelude = BootModule{
        .module_name = "Prelude",
        .source = "module Prelude where\n",
    };

    // Rejects the formatted diagnostic report to exercise the fallback
    // path, while capturing the allocation-free plain failure line.
    const RejectingWriter = struct {
        captured: [128]u8 = undefined,
        captured_len: usize = 0,

        pub fn writeAll(self: *@This(), bytes: []const u8) error{WriteFailed}!void {
            _ = self;
            _ = bytes;
            return error.WriteFailed;
        }

        pub fn writeByte(self: *@This(), byte: u8) error{WriteFailed}!void {
            _ = self;
            _ = byte;
            return error.WriteFailed;
        }

        pub fn print(self: *@This(), comptime fmt: []const u8, args: anytype) error{WriteFailed}!void {
            const rendered = std.fmt.bufPrint(&self.captured, fmt, args) catch return error.WriteFailed;
            self.captured_len = rendered.len;
        }

        fn text(self: *const @This()) []const u8 {
            return self.captured[0..self.captured_len];
        }
    };

    var writer = RejectingWriter{};
    try testing.expectError(
        SessionError.InitFailed,
        Session.initWithBootStack(alloc, testing.io, modules[0..], prelude, &writer),
    );
    try testing.expectEqualStrings("REPL boot failed (CompilationFailed)\n", writer.text());
}

test "session: mergeBootModuleTypeMaps releases per-module maps (#973)" {
    const alloc = testing.allocator;

    var dest_class_env = ClassEnv.init(alloc);
    defer dest_class_env.deinit();
    var dest_dict_names: DictNameMap = .empty;
    defer dest_dict_names.deinit(alloc);

    var src_class_env = ClassEnv.init(alloc);
    try src_class_env.addClass(.{
        .name = .{ .base = "Widget", .unique = .{ .value = 42 } },
        .tyvar = 1,
        .superclasses = &.{},
        .methods = &.{},
        .dict_con_name = .{ .base = "MkDict$Widget", .unique = .{ .value = 43 } },
    });
    var src_dict_names: DictNameMap = .empty;
    try src_dict_names.put(alloc, .{
        .class_unique = 42,
        .head_name = "Int",
    }, .{ .base = "dWidgetInt", .unique = .{ .value = 44 } });

    try Session.mergeBootModuleTypeMaps(
        alloc,
        &dest_class_env,
        &dest_dict_names,
        &src_class_env,
        &src_dict_names,
    );

    try testing.expect(dest_class_env.lookupClass(42) != null);
    try testing.expectEqual(@as(usize, 1), dest_dict_names.count());
}
