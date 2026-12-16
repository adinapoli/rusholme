//! Renamer: resolve bare AST names to unique `Name` values and check scope.
//!
//! This is the first pass after parsing.  The parser produces an AST where
//! every identifier is a raw `[]const u8`.  The renamer walks the AST and
//! replaces each identifier with a globally-unique `Name` value (base string
//! + `Unique`), so that downstream passes (typechecker, Core lowering) can
//! compare binders by identity rather than string equality.
//!
//! ## What the renamer does
//!
//! 1. **Allocates fresh `Name`s** for every binding site (top-level
//!    definitions, lambda parameters, let-bindings, case alternatives,
//!    pattern variables, type variables).
//! 2. **Resolves reference sites** by looking up the current `Scope`.
//!    An unbound reference emits a structured `Diagnostic` and continues.
//! 3. **Pre-populates built-in names** (Prelude functions and types used in
//!    M1 programs) so that programs referencing `putStrLn`, `Int`, etc.
//!    resolve correctly without imports.
//! 4. **Detects duplicate top-level bindings** (same base name defined twice
//!    at module scope).
//!
//! ## What the renamer does NOT do
//!
//! - Type inference or kind checking (that's the typechecker).
//! - Module imports (M1 scope: every name is a built-in or locally defined).
//! - Fixity resolution (a later pass can do this using the renamed names).
//!
//! ## Output
//!
//! `rename` returns a `RenamedModule` — a parallel structure to `ast.Module`
//! where every `[]const u8` name that was a binder or reference has been
//! replaced with a `naming.Name`.  The original `[]const u8` remains
//! accessible as `Name.base` for display.
//!
//! ## Error handling
//!
//! Errors are collected into the caller-supplied `DiagnosticCollector` (no
//! fail-fast).  On an unbound reference the renamer substitutes a synthetic
//! `Name` whose unique is distinct from every other name, so downstream
//! passes continue without crashing.  The caller should check
//! `diags.hasErrors()` before proceeding to typechecking.
//!
//! ## References
//!
//! - GHC renamer: `compiler/GHC/Rename/`
//! - Haskell 2010 Report §4 (declarations and bindings)

const std = @import("std");
const ast = @import("../frontend/ast.zig");
const naming = @import("../naming/unique.zig");
const diag_mod = @import("../diagnostics/diagnostic.zig");
const span_mod = @import("../diagnostics/span.zig");

pub const Name = naming.Name;
pub const Unique = naming.Unique;
pub const UniqueSupply = naming.UniqueSupply;
pub const Diagnostic = diag_mod.Diagnostic;
pub const DiagnosticCollector = diag_mod.DiagnosticCollector;
pub const DiagnosticCode = diag_mod.DiagnosticCode;
pub const Severity = diag_mod.Severity;
pub const SourceSpan = span_mod.SourceSpan;
pub const SourcePos = span_mod.SourcePos;

const known_mod = @import("../naming/known.zig");
const Known = known_mod;

fn filterAllowsValue(filter: ?Known.PreludeFilter, name: []const u8) bool {
    return if (filter) |f| f.allowsValue(name) else true;
}

fn filterAllowsType(filter: ?Known.PreludeFilter, name: []const u8) bool {
    return if (filter) |f| f.allowsType(name) else true;
}

fn filterAllowsConstructor(filter: ?Known.PreludeFilter, type_name: []const u8, con_name: []const u8) bool {
    return if (filter) |f| f.allowsConstructor(type_name, con_name) else true;
}

fn filterAllowsClass(filter: ?Known.PreludeFilter, name: []const u8) bool {
    return if (filter) |f| f.allowsClass(name) else true;
}

// ── Scope ──────────────────────────────────────────────────────────────

/// A single scope frame: maps source names to unique `Name` values.
///
/// Frames are chained in a singly-linked list.  The innermost frame is
/// searched first (innermost-scope wins).
const Frame = struct {
    bindings: std.StringHashMapUnmanaged(Name),
    parent: ?*Frame,

    fn init() Frame {
        return .{ .bindings = .{}, .parent = null };
    }

    fn deinit(self: *Frame, alloc: std.mem.Allocator) void {
        self.bindings.deinit(alloc);
    }
};

/// A lexical scope stack for the renamer.
///
/// `push` creates a new innermost frame; `pop` destroys it.  `lookup`
/// searches from innermost to outermost.
pub const Scope = struct {
    alloc: std.mem.Allocator,
    /// Pointer to the innermost (current) frame.
    current: *Frame,

    /// Initialise a scope with an empty global frame.
    pub fn init(alloc: std.mem.Allocator) !Scope {
        const frame = try alloc.create(Frame);
        frame.* = Frame.init();
        return .{ .alloc = alloc, .current = frame };
    }

    pub fn deinit(self: *Scope) void {
        var frame: ?*Frame = self.current;
        while (frame) |f| {
            const parent = f.parent;
            f.deinit(self.alloc);
            self.alloc.destroy(f);
            frame = parent;
        }
    }

    /// Push a new empty scope frame.
    pub fn push(self: *Scope) !void {
        const frame = try self.alloc.create(Frame);
        frame.* = Frame.init();
        frame.parent = self.current;
        self.current = frame;
    }

    /// Pop the innermost scope frame (must not pop the global frame).
    pub fn pop(self: *Scope) void {
        const frame = self.current;
        self.current = frame.parent orelse return; // global frame: no-op
        frame.deinit(self.alloc);
        self.alloc.destroy(frame);
    }

    /// Bind `src_name` to `name` in the current (innermost) frame.
    pub fn bind(self: *Scope, src_name: []const u8, name: Name) !void {
        try self.current.bindings.put(self.alloc, src_name, name);
    }

    /// Look up `src_name`, searching from innermost to outermost frame.
    /// Returns `null` if not found.
    pub fn lookup(self: *const Scope, src_name: []const u8) ?Name {
        var frame: ?*const Frame = self.current;
        while (frame) |f| {
            if (f.bindings.get(src_name)) |n| return n;
            frame = f.parent;
        }
        return null;
    }

    /// True if `src_name` is bound in the *current* (innermost) frame only.
    /// Used for duplicate-binding detection within the same scope level.
    pub fn boundInCurrentFrame(self: *const Scope, src_name: []const u8) bool {
        return self.current.bindings.contains(src_name);
    }

    /// Collect all source names bound in any scope frame into `results`.
    ///
    /// Walks from the innermost frame outward. Inner-frame names shadow
    /// outer ones at runtime, but for completion all names are included.
    /// The returned slices point into the scope's hash maps and are
    /// valid as long as the scope (and its frames) live.
    pub fn collectNames(
        self: *const Scope,
        alloc: std.mem.Allocator,
        results: *std.ArrayListUnmanaged([]const u8),
    ) !void {
        var frame: ?*Frame = self.current;
        while (frame) |f| {
            var it = f.bindings.keyIterator();
            while (it.next()) |key| {
                try results.append(alloc, key.*);
            }
            frame = f.parent;
        }
    }
};

// ── RenameEnv ──────────────────────────────────────────────────────────

/// Top-level renaming environment threaded through the renamer.
pub const RenameEnv = struct {
    alloc: std.mem.Allocator,
    supply: *UniqueSupply,
    scope: Scope,
    diags: *DiagnosticCollector,
    /// Maps a record constructor's source name to its field names in
    /// declaration order.  Populated in Pass 1 and consulted in Pass 2 to
    /// desugar record-construction syntax (`Con { f = e, ... }`) into a
    /// positional constructor application.  Only constructors declared with
    /// record fields appear here.
    con_field_order: std.StringHashMapUnmanaged([]const []const u8) = .empty,
    /// Whether integer literals are rewritten into `fromInteger n` (#140).
    ///
    /// Enabled whenever the implicit Prelude is active (i.e. the module is
    /// not `NoImplicitPrelude`).  Even if an explicit `import Prelude`
    /// specification hides or omits `fromInteger`, the rewrite still runs so
    /// that resolving `fromInteger` through the normal scope emits a
    /// structured E003 "variable not in scope" diagnostic during literal
    /// renaming instead of silently treating the literal as a monomorphic
    /// `Int`.
    ///
    /// Under `NoImplicitPrelude` the boot module is not loaded, so the
    /// literal stays monomorphic (`Int`) — UNLESS the module itself declares
    /// or imports a `Num` class (e.g. `GHC.Base`, which *defines* the
    /// wired-in `Num`/`fromInteger` under `NoImplicitPrelude`); that
    /// visibility refinement is #904's enabling change.  Arbitrary
    /// `NoImplicitPrelude` modules importing a differently-named
    /// `fromInteger` remain out of scope — tracked in #912.
    overload_int_literals: bool,
    /// True when the module carries `{-# LANGUAGE NoImplicitPrelude #-}`
    /// and has no explicit `import Prelude`. Boot modules in that mode keep
    /// the wired-in `>>=`/`>>` fallback for do-notation desugaring; all
    /// other modules resolve those names through the normal scope so import
    /// specifications are honoured.
    wired_prelude_fallback: bool,
    /// Set of class type names declared by (or imported into) the module
    /// being renamed.  Consulted only under `NoImplicitPrelude` to decide
    /// whether `overload_int_literals` may flip on: the rewrite needs a
    /// visible `Num` class to type `fromInteger` against (#904).
    visible_class_names: std.StringHashMapUnmanaged(void) = .empty,
    /// Uniques of imported data type constructors seeded for type/class
    /// resolution only.  They must not resolve as term-level names (e.g.
    /// `import A (T)` for `data T = T | U`); rejecting them here yields a
    /// clear E003 instead of a typechecker "renamer bug" E002.
    type_only_uniques: std.AutoHashMapUnmanaged(u64, void) = .empty,
    /// Uniques of imported entities that are visible at term level.  Kept
    /// separate from `type_only_uniques` so multiple import declarations
    /// union their visibility: re-importing a type via `import A (T)` after
    /// `import A (T(..))` must not demote a shared type/constructor unique
    /// back to type-only.
    term_visible_uniques: std.AutoHashMapUnmanaged(u64, void) = .empty,
    /// Uniques of names seeded from imported module interfaces.  Imported
    /// names are shadowable by a local top-level definition (Haskell 2010
    /// §5.3), even when the import's unique lies outside the reserved
    /// builtin range — boot modules such as GHC.Base mint fresh uniques for
    /// their binders (e.g. `seq`), so the reserved-range test alone would
    /// misreport a shadowed `seq` as a duplicate definition (#954).
    imported_uniques: std.AutoHashMapUnmanaged(u64, void) = .empty,

    pub fn init(
        alloc: std.mem.Allocator,
        supply: *UniqueSupply,
        diags: *DiagnosticCollector,
        no_implicit_prelude: bool,
    ) !RenameEnv {
        return initWithPreludeFilter(alloc, supply, diags, no_implicit_prelude, null);
    }

    /// Like `init`, but restricts wired-in Prelude names to those visible
    /// under `prelude_filter` (derived from the module's implicit/explicit
    /// `import Prelude` specification).  A `NoImplicitPrelude` module with an
    /// explicit `import Prelude` receives a filter and has it honoured; a
    /// bare `NoImplicitPrelude` module passes `null` and keeps the legacy
    /// wired-in builtin semantics.
    pub fn initWithPreludeFilter(
        alloc: std.mem.Allocator,
        supply: *UniqueSupply,
        diags: *DiagnosticCollector,
        no_implicit_prelude: bool,
        prelude_filter: ?Known.PreludeFilter,
    ) !RenameEnv {
        const wired_prelude_fallback = no_implicit_prelude and prelude_filter == null;
        var env = RenameEnv{
            .alloc = alloc,
            .supply = supply,
            .scope = try Scope.init(alloc),
            .diags = diags,
            .overload_int_literals = !no_implicit_prelude,
            .wired_prelude_fallback = wired_prelude_fallback,
        };
        errdefer env.deinit();
        try env.populateWiredIn(prelude_filter);
        if (!wired_prelude_fallback) try env.populatePreludeFns(prelude_filter);
        return env;
    }

    pub fn deinit(self: *RenameEnv) void {
        self.scope.deinit();
        self.con_field_order.deinit(self.alloc);
        self.visible_class_names.deinit(self.alloc);
        self.type_only_uniques.deinit(self.alloc);
        self.term_visible_uniques.deinit(self.alloc);
        self.imported_uniques.deinit(self.alloc);
    }

    /// Record that `name` was imported so a local top-level definition may
    /// shadow it without triggering a duplicate-definition diagnostic.
    pub fn markImportedName(self: *RenameEnv, name: Name) std.mem.Allocator.Error!void {
        try self.imported_uniques.put(self.alloc, name.unique.value, {});
    }

    /// Can a local top-level binding shadow an existing binding with this
    /// unique?  Reserved uniques are wired-in builtins; imported uniques
    /// come from seeded module interfaces.
    fn isShadowable(self: *const RenameEnv, existing: Name) bool {
        return existing.unique.value < Known.reserved_range_end or
            self.imported_uniques.contains(existing.unique.value);
    }

    /// Enable the `fromInteger` literal rewrite (#140) for a
    /// `NoImplicitPrelude` module that nevertheless has a `Num` class in
    /// scope — either because the module *is* the boot module that defines
    /// it (`GHC.Base`), or because it imports one.  Without this, integer
    /// literals in such modules stay monomorphic `Int`, which breaks the
    /// numeric class's own default bodies (`asinh`/`acosh`/`atanh`, #904).
    ///
    /// No-op for ordinary modules (the rewrite is already on whenever the
    /// implicit Prelude is in scope).
    pub fn enableOverloadedIntLiterals(self: *RenameEnv) void {
        self.overload_int_literals = true;
    }

    /// Whether the module being renamed has a `Num` class in scope despite
    /// `NoImplicitPrelude`: declared by the module itself (as `GHC.Base`
    /// does) or imported (seeded into `visible_class_names` by the driver).
    pub fn hasVisibleNumClass(self: *const RenameEnv, decls: []const ast.Decl) bool {
        if (self.visible_class_names.contains("Num")) return true;
        for (decls) |d| {
            switch (d) {
                .Class => |cd| if (std.mem.eql(u8, cd.class_name, "Num")) return true,
                else => {},
            }
        }
        return false;
    }

    /// Allocate a fresh `Name` for a new binding site.
    pub fn freshName(self: *RenameEnv, base: []const u8) Name {
        return self.supply.freshName(base);
    }

    /// Bind an imported data type constructor's name in the scope for
    /// type/class resolution, marking its unique as type-only so term uses
    /// are rejected as unbound.
    ///
    /// Multiple import declarations union their visibility, so if this
    /// unique (or this source name) is already term-visible from an earlier
    /// import, leave the term binding untouched and do not re-mark it
    /// type-only.  For `data T = T`, `import A (T(..))` followed by
    /// `import A (T)` must keep the constructor usable at term level.
    pub fn bindImportedTypeName(self: *RenameEnv, src_name: []const u8, name: Name) !void {
        if (self.term_visible_uniques.contains(name.unique.value)) return;
        if (self.scope.lookup(src_name)) |existing| {
            if (self.term_visible_uniques.contains(existing.unique.value)) return;
        }
        try self.scope.bind(src_name, name);
        try self.type_only_uniques.put(self.alloc, name.unique.value, {});
    }

    /// Bind an imported term-level entity (value or class method) in the
    /// scope and record its unique as term-visible.
    pub fn bindImportedValue(self: *RenameEnv, src_name: []const u8, name: Name) !void {
        try self.scope.bind(src_name, name);
        try self.term_visible_uniques.put(self.alloc, name.unique.value, {});
        _ = self.type_only_uniques.remove(name.unique.value);
    }

    /// Bind an imported data constructor's name in the scope for term and
    /// pattern resolution.  A type and its constructor may share both name
    /// and unique (e.g. `data T = T`), so binding the constructor must clear
    /// any type-only marking left by `bindImportedTypeName`.
    pub fn bindImportedConstructor(self: *RenameEnv, src_name: []const u8, name: Name) !void {
        try self.bindImportedValue(src_name, name);
    }

    /// Resolve a reference.  Emits `unbound_variable` if not found and
    /// returns a synthetic name so processing can continue.
    pub fn resolve(self: *RenameEnv, src_name: []const u8, span: SourceSpan) !Name {
        if (self.scope.lookup(src_name)) |n| {
            if (!self.type_only_uniques.contains(n.unique.value)) return n;
        }
        // Emit diagnostic and return a fresh synthetic name.
        const msg = try std.fmt.allocPrint(
            self.alloc,
            "variable not in scope: `{s}`",
            .{src_name},
        );
        try self.diags.emit(self.alloc, .{
            .severity = .@"error",
            .code = .unbound_variable,
            .span = span,
            .message = msg,
        });
        return self.supply.freshName(src_name);
    }

    /// Populate the scope with names that are always in scope regardless of
    /// language extensions.  This includes primitive types, wired-in data
    /// constructors, type classes, and numeric class methods needed for
    /// desugaring (e.g. `fromInteger` for integer literals).
    ///
    /// Known shortcoming: names are minted here with fresh uniques each time
    /// `RenameEnv.init` is called, so the same built-in gets a different
    /// unique across compilation units.  A stable built-in table (keyed by
    /// a known initial unique range) is tracked in follow-up issue #166.
    fn populateWiredIn(self: *RenameEnv, filter: ?Known.PreludeFilter) !void {
        // Primitive types
        if (filterAllowsType(filter, "Int")) try self.scope.bind("Int", Known.Type.Int);
        if (filterAllowsType(filter, "Integer")) try self.scope.bind("Integer", Known.Type.Integer);
        if (filterAllowsType(filter, "Double")) try self.scope.bind("Double", Known.Type.Double);
        if (filterAllowsType(filter, "Float")) try self.scope.bind("Float", Known.Type.Float);
        if (filterAllowsType(filter, "Bool")) try self.scope.bind("Bool", Known.Type.Bool);
        if (filterAllowsType(filter, "Char")) try self.scope.bind("Char", Known.Type.Char);
        if (filterAllowsType(filter, "String")) try self.scope.bind("String", Known.Type.String);
        if (filterAllowsType(filter, "IO")) try self.scope.bind("IO", Known.Type.IO);
        if (filterAllowsType(filter, "Maybe")) try self.scope.bind("Maybe", Known.Type.Maybe);
        if (filterAllowsType(filter, "Either")) try self.scope.bind("Either", Known.Type.Either);
        // Note: unified namespace for now, type "[]" and "()" win over constructors
        // if they were different. In M1 we typically only use one at a time
        // in a given context (type signature vs expression).  List and unit
        // syntax are built-in, so they stay available regardless of imports.
        try self.scope.bind("[]", Known.Type.List);
        try self.scope.bind("()", Known.Type.Unit);

        // Data constructors
        if (filterAllowsConstructor(filter, "Bool", "True")) try self.scope.bind("True", Known.Con.True);
        if (filterAllowsConstructor(filter, "Bool", "False")) try self.scope.bind("False", Known.Con.False);
        if (filterAllowsConstructor(filter, "Maybe", "Nothing")) try self.scope.bind("Nothing", Known.Con.Nothing);
        if (filterAllowsConstructor(filter, "Maybe", "Just")) try self.scope.bind("Just", Known.Con.Just);
        if (filterAllowsConstructor(filter, "Either", "Left")) try self.scope.bind("Left", Known.Con.Left);
        if (filterAllowsConstructor(filter, "Either", "Right")) try self.scope.bind("Right", Known.Con.Right);

        // Special cases for list/tuple constructors that might be used as identifiers
        // (though often they are special syntactic forms).  Always built in.
        // Since we have a unified namespace, we prefer the data constructor for (:)
        try self.scope.bind("(:)", Known.Con.Cons);
        try self.scope.bind(":", Known.Con.Cons);
        // Tuple constructors as identifiers: `(,)`, `(,,)`, … up to the max
        // wired arity.
        var tuple_arity: usize = 2;
        while (tuple_arity <= Known.Con.max_tuple_arity) : (tuple_arity += 1) {
            const t = Known.Con.tuple(tuple_arity).?;
            try self.scope.bind(t.base, t);
        }

        // Type classes (stable IDs for dictionary-passing translation)
        if (filterAllowsClass(filter, "Eq")) try self.scope.bind("Eq", Known.Class.Eq);
        if (filterAllowsClass(filter, "Ord")) try self.scope.bind("Ord", Known.Class.Ord);
        if (filterAllowsClass(filter, "Show")) try self.scope.bind("Show", Known.Class.Show);
        if (filterAllowsClass(filter, "Read")) try self.scope.bind("Read", Known.Class.Read);
        if (filterAllowsClass(filter, "Num")) try self.scope.bind("Num", Known.Class.Num);
        if (filterAllowsClass(filter, "Enum")) try self.scope.bind("Enum", Known.Class.Enum);
        if (filterAllowsClass(filter, "Bounded")) try self.scope.bind("Bounded", Known.Class.Bounded);
        if (filterAllowsClass(filter, "Monad")) try self.scope.bind("Monad", Known.Class.Monad);
        if (filterAllowsClass(filter, "Functor")) try self.scope.bind("Functor", Known.Class.Functor);
        if (filterAllowsClass(filter, "Applicative")) try self.scope.bind("Applicative", Known.Class.Applicative);

        // `fromInteger` and `negate` are needed for desugaring: integer
        // literals desugar to `fromInteger n`, and negation (`-x`) desugars
        // to `negate x`.  All other Num methods (abs, signum, …) are plain
        // Prelude functions suppressed by NoImplicitPrelude.
        if (filterAllowsValue(filter, "fromInteger")) try self.scope.bind("fromInteger", Known.Fn.fromInteger);
        if (filterAllowsValue(filter, "negate")) try self.scope.bind("negate", Known.Fn.negate);
    }

    /// Populate the scope with Prelude functions that are suppressed when
    /// the module carries {-# LANGUAGE NoImplicitPrelude #-}.
    fn populatePreludeFns(self: *RenameEnv, filter: ?Known.PreludeFilter) !void {
        if (filterAllowsValue(filter, "putStrLn")) try self.scope.bind("putStrLn", Known.Fn.putStrLn);
        if (filterAllowsValue(filter, "putStr")) try self.scope.bind("putStr", Known.Fn.putStr);
        if (filterAllowsValue(filter, "print")) try self.scope.bind("print", Known.Fn.print);
        if (filterAllowsValue(filter, "getLine")) try self.scope.bind("getLine", Known.Fn.getLine);
        if (filterAllowsValue(filter, "return")) try self.scope.bind("return", Known.Fn.@"return");
        if (filterAllowsValue(filter, "error")) try self.scope.bind("error", Known.Fn.@"error");
        if (filterAllowsValue(filter, "undefined")) try self.scope.bind("undefined", Known.Fn.undefined);
        if (filterAllowsValue(filter, "head")) try self.scope.bind("head", Known.Fn.head);
        if (filterAllowsValue(filter, "tail")) try self.scope.bind("tail", Known.Fn.tail);
        if (filterAllowsValue(filter, "null")) try self.scope.bind("null", Known.Fn.null_);
        if (filterAllowsValue(filter, "length")) try self.scope.bind("length", Known.Fn.length);
        if (filterAllowsValue(filter, "map")) try self.scope.bind("map", Known.Fn.map);
        if (filterAllowsValue(filter, "filter")) try self.scope.bind("filter", Known.Fn.filter);
        if (filterAllowsValue(filter, "foldl")) try self.scope.bind("foldl", Known.Fn.foldl);
        if (filterAllowsValue(filter, "foldr")) try self.scope.bind("foldr", Known.Fn.foldr);
        if (filterAllowsValue(filter, "concat")) try self.scope.bind("concat", Known.Fn.concat);
        if (filterAllowsValue(filter, "zip")) try self.scope.bind("zip", Known.Fn.zip);
        if (filterAllowsValue(filter, "unzip")) try self.scope.bind("unzip", Known.Fn.unzip);
        if (filterAllowsValue(filter, "abs")) try self.scope.bind("abs", Known.Fn.abs);
        if (filterAllowsValue(filter, "signum")) try self.scope.bind("signum", Known.Fn.signum);
        if (filterAllowsValue(filter, "show")) try self.scope.bind("show", Known.Fn.show);
        if (filterAllowsValue(filter, "read")) try self.scope.bind("read", Known.Fn.read);
        if (filterAllowsValue(filter, "otherwise")) try self.scope.bind("otherwise", Known.Fn.otherwise);
        // Do-notation desugaring resolves `>>=`/`>>` through the normal
        // scope, so bind them here (honouring the Prelude import spec).
        // Without these, a module compiled without a Prelude interface
        // (`compileSingle` in a unit test) would report valid `do` blocks
        // as E003 even though no import spec hid them.
        if (filterAllowsValue(filter, ">>=")) try self.scope.bind(">>=", Known.Fn.bind);
        if (filterAllowsValue(filter, ">>")) try self.scope.bind(">>", Known.Fn.then);
        if (filterAllowsValue(filter, "seq")) try self.scope.bind("seq", Known.Fn.seq);
    }
};

// ── Renamed AST ────────────────────────────────────────────────────────
//
// Each node mirrors its `ast.*` counterpart but with `[]const u8` binder
// fields replaced by `Name`.  Reference sites in expressions use `Name`
// too.  Spans are preserved unchanged.
//
// M1 scope: we cover the subset of the AST needed for simple programs
// (function definitions, lambdas, let, case, do-notation, literals).
// Class / instance / foreign declarations are passed through structurally
// with names renamed where reachable.

/// A renamed expression.
pub const RExpr = union(enum) {
    Var: struct { name: Name, span: SourceSpan },
    Lit: ast.Literal,
    App: struct { fn_expr: *const RExpr, arg_expr: *const RExpr },
    InfixApp: struct { left: *const RExpr, op: Name, op_span: SourceSpan, right: *const RExpr },
    LeftSection: struct { expr: *const RExpr, op: Name, op_span: SourceSpan },
    RightSection: struct { op: Name, op_span: SourceSpan, expr: *const RExpr },
    Lambda: struct { params: []const Name, param_spans: []const SourceSpan, body: *const RExpr },
    Let: struct { binds: []const RDecl, body: *const RExpr },
    Case: struct { scrutinee: *const RExpr, alts: []const RAlt },
    If: struct { condition: *const RExpr, then_expr: *const RExpr, else_expr: *const RExpr },
    /// `do { … }` — kept as statements; the Core desugarer folds them into
    /// `>>=`/`>>` applications.
    ///
    /// Carries the *resolved* `Monad` method names, the way the
    /// arithmetic-sequence variants carry `fn_name`: when a Prelude is in
    /// scope these are the `Monad` class methods, so the typechecker can
    /// record a `Monad m` constraint and the desugarer can dispatch the
    /// block through the solved dictionary.  Boot modules compiled with
    /// `NoImplicitPrelude` fall back to the wired-in do-notation names,
    /// which the backend sequences structurally.
    ///
    /// `evidence_unique` is a fresh per-block id: it keys this block's
    /// `Monad m` evidence so two do-blocks in one module never collide.
    Do: struct {
        stmts: []const RStmt,
        /// Resolved `>>=` only when Haskell 2010 §3.14 needs it (a
        /// non-final generator); `null` otherwise.
        bind_name: ?Name,
        /// Resolved `>>` only when §3.14 needs it (a non-final
        /// qualifier/statement); `null` otherwise.
        then_name: ?Name,
        evidence_unique: Unique,
    },
    Tuple: []const RExpr,
    List: []const RExpr,
    /// Arithmetic sequences (Haskell 2010 §3.10)
    /// Each variant carries the resolved `fn_name` — the Prelude function
    /// (enumFrom, enumFromTo, …) looked up from the renamer scope so the
    /// desugarer can emit a correct function call without a second lookup.
    EnumFrom: struct { from: *const RExpr, fn_name: Name, span: SourceSpan },
    EnumFromThen: struct { from: *const RExpr, then: *const RExpr, fn_name: Name, span: SourceSpan },
    EnumFromTo: struct { from: *const RExpr, to: *const RExpr, fn_name: Name, span: SourceSpan },
    EnumFromThenTo: struct { from: *const RExpr, then: *const RExpr, to: *const RExpr, fn_name: Name, span: SourceSpan },
    TypeAnn: struct { expr: *const RExpr, type: ast.Type },
    /// Type application: f @Int (GHC TypeApplications extension)
    TypeApp: struct { fn_expr: *const RExpr, type: ast.Type, span: SourceSpan },
    Negate: *const RExpr,
    Paren: *const RExpr,
    // Record construction (`Con { x = 1 }`) and record update (`p { x = 5 }`)
    // are desugared during renaming — into a positional constructor
    // application and a field-copying case respectively — so there are no
    // `RecordCon`/`RecordUpdate` nodes here. See the corresponding arms of
    // `renameExpr`.
    /// Field selector: x .point (GHC extension, not in Haskell 2010)
    Field: struct { expr: *const RExpr, field_name: []const u8, span: SourceSpan },
};

/// A renamed pattern.
pub const RPat = union(enum) {
    /// Variable pattern — introduces a new binding.
    Var: struct { name: Name, span: SourceSpan },
    /// Constructor pattern.
    Con: struct { name: Name, con_span: SourceSpan, args: []const RPat },
    Lit: ast.Literal,
    Wild: SourceSpan,
    AsPat: struct { name: Name, span: SourceSpan, pat: *const RPat },
    Tuple: []const RPat,
    List: []const RPat,
    InfixCon: struct { left: *const RPat, con: Name, con_span: SourceSpan, right: *const RPat },
    Negate: *const RPat,
    Paren: *const RPat,
    // Record patterns (`Con { x = a }`) are desugared into positional
    // constructor patterns during renaming, so there is no `RecPat` node
    // here — see the `.RecPat` arm of `renamePat`.
};

/// A renamed right-hand side.
pub const RRhs = union(enum) {
    UnGuarded: RExpr,
    Guarded: []const RGuardedRhs,
};

pub const RGuardedRhs = struct {
    guards: []const RGuard,
    rhs: RExpr,
};

pub const RGuard = union(enum) {
    /// Pattern guard: pat <- expr
    PatGuard: struct { pat: RPat, expr: RExpr },
    /// Boolean guard: condition (expression evaluating to Bool)
    ExprGuard: RExpr,
};

/// A renamed case alternative.
pub const RAlt = struct {
    pattern: RPat,
    rhs: RRhs,
    span: SourceSpan,
};

/// A renamed do-notation statement.
pub const RStmt = union(enum) {
    Generator: struct { pat: RPat, expr: RExpr },
    Qualifier: RExpr,
    Stmt: RExpr,
    LetStmt: []const RDecl,
};

/// A renamed match equation.
pub const RMatch = struct {
    patterns: []const RPat,
    rhs: RRhs,
    span: SourceSpan,
};

/// A renamed top-level or local declaration.
pub const RDecl = union(enum) {
    /// Function binding (one or more equations sharing the same `Name`).
    FunBind: struct { name: Name, equations: []const RMatch, span: SourceSpan },
    /// Pattern binding: `p = e`.
    PatBind: struct { pattern: RPat, rhs: RRhs, span: SourceSpan },
    /// Type signature — kept for the typechecker; names resolved.
    TypeSig: struct { names: []const Name, type: ast.Type, span: SourceSpan },
    /// Type class declaration.
    ClassDecl: RClassDecl,
    /// Type class instance declaration.
    InstanceDecl: RInstanceDecl,
    /// Data declaration (algebraic data type).
    DataDecl: RDataDecl,
    /// Foreign import: `foreign import <conv> "name" binding :: Type`,
    /// where `<conv>` is `prim` (GRIN PrimOp) or `ccall` (C call to an
    /// RTS function, #536).
    ForeignPrim: struct {
        /// The renamed Haskell binding name (with unique ID).
        name: Name,
        /// The raw imported name: a PrimOp string (e.g., "add_Int") for
        /// `prim`, or a C symbol (e.g., "rts_putStrLn") for `ccall`.
        primop_name: []const u8,
        /// The declared type signature (AST-level, not yet elaborated).
        type: ast.Type,
        /// Which foreign calling convention the declaration used.
        convention: ForeignConvention,
        span: SourceSpan,
    },
};

/// Foreign import calling conventions accepted by the renamer (#536).
pub const ForeignConvention = enum {
    /// GRIN PrimOp — lowered to LLVM instructions or RTS libcalls via
    /// PrimOp alias normalisation.
    prim,
    /// Direct C-calling-convention call to an RTS symbol.
    ccall,
};

/// A renamed data constructor declaration.
pub const RConDecl = struct {
    name: Name,
    fields: []const ast.FieldDecl,
    span: SourceSpan,
};

/// Information about a record field selector function.
pub const RSelectorInfo = struct {
    name: Name,
    field_type: ast.Type,
};

/// A renamed data declaration.
pub const RDataDecl = struct {
    name: Name,
    tyvars: []const []const u8,
    constructors: []const RConDecl,
    span: SourceSpan,
    /// Record field selectors generated for this data type.
    /// Maps field name -> selector information.
    /// The typechecker uses this to generate proper type schemes.
    selectors: std.StringHashMapUnmanaged(RSelectorInfo),
};

/// A renamed type class assertion: `ClassName type1 type2 ...`.
pub const RAssertion = struct {
    class_name: Name,
    types: []const ast.Type,
};

/// A renamed class method signature (with optional default).
pub const RClassMethod = struct {
    name: Name,
    type: ast.Type,
    /// Optional default implementation. Stored as a slice of renamed `RMatch` equations
    /// so that multi-equation defaults are preserved.
    default_impl: ?[]const RMatch,
};

/// A renamed type class declaration.
pub const RClassDecl = struct {
    name: Name,
    tyvar: Name,
    superclasses: []const RAssertion,
    methods: []const RClassMethod,
    span: SourceSpan,
};

/// A renamed instance method binding.
pub const RInstanceBinding = struct {
    name: Name,
    equations: []const RMatch,
    span: SourceSpan,
};

/// A renamed type class instance declaration.
pub const RInstanceDecl = struct {
    class_name: Name,
    instance_type: ast.Type,
    context: []const RAssertion,
    bindings: []const RInstanceBinding,
    /// Overlap pragma carried over from the surface AST.
    overlap: ast.OverlapMode = .none,
    span: SourceSpan,
};

/// A fully-renamed module.
pub const RenamedModule = struct {
    module_name: []const u8,
    declarations: []const RDecl,
    span: SourceSpan,
};

/// A synthetic source span for compiler-generated binders that have no
/// corresponding source location (e.g. pattern variables whose span is not

// ── Error set ─────────────────────────────────────────────────────────

/// Errors that the rename family of functions can return.
///
/// Zig cannot infer the error set of mutually-recursive functions, so we
/// declare it explicitly here and annotate every rename* helper with it.
pub const RenameError = std.mem.Allocator.Error;

// ── rename (entry point) ───────────────────────────────────────────────

/// Rename an entire parsed module.
///
/// Allocates all renamed nodes in `env.alloc` (expected to be an arena).
/// Errors are collected in `env.diags`; the caller should check
/// `env.diags.hasErrors()` before proceeding.
pub fn rename(module: ast.Module, env: *RenameEnv) !RenamedModule {
    // ── Pass 1: register all top-level binders ──────────────────────────
    // We need all top-level names visible to each other (mutual recursion)
    // before we descend into right-hand sides.
    var top_names = std.StringHashMapUnmanaged(Name){};
    defer top_names.deinit(env.alloc);

    for (module.declarations) |decl| {
        switch (decl) {
            .FunBind => |fb| {
                if (env.scope.boundInCurrentFrame(fb.name)) {
                    // Check if it is a Prelude built-in or imported name
                    // being shadowed.  User-defined functions are allowed to
                    // shadow built-ins/imports (e.g. defining a custom
                    // `head`/`seq`).  Only genuine duplicate user-level
                    // definitions are rejected.
                    const existing = env.scope.lookup(fb.name).?;
                    if (!env.isShadowable(existing)) {
                        // Genuine duplicate top-level binding.
                        const msg = try std.fmt.allocPrint(
                            env.alloc,
                            "duplicate definition: `{s}`",
                            .{fb.name},
                        );
                        try env.diags.emit(env.alloc, .{
                            .severity = .@"error",
                            .code = .duplicate_definition,
                            .span = fb.span,
                            .message = msg,
                        });
                    } else {
                        // Shadowing a Prelude built-in — rebind to the
                        // user's definition.  Scope.bind overwrites the
                        // existing entry, which is exactly what we want.
                        const n = env.freshName(fb.name);
                        try env.scope.bind(fb.name, n);
                        try top_names.put(env.alloc, fb.name, n);
                    }
                } else {
                    const n = env.freshName(fb.name);
                    try env.scope.bind(fb.name, n);
                    try top_names.put(env.alloc, fb.name, n);
                }
            },
            .PatBind => |pb| {
                // Collect binders introduced by the pattern.
                var binders: std.ArrayListUnmanaged(PatBinder) = .empty;
                defer binders.deinit(env.alloc);
                try collectPatBinders(pb.pattern, env, &binders);
                for (binders.items) |b| {
                    try top_names.put(env.alloc, b.src, b.name);
                }
            },
            .TypeSig => |ts| {
                // Type signatures don't introduce new binders at pass 1;
                // their names will be looked up in pass 2.
                _ = ts;
            },
            .Foreign => |fd| {
                // Foreign imports introduce a new top-level binding.
                const n = env.freshName(fd.binding_name);
                try env.scope.bind(fd.binding_name, n);
                try top_names.put(env.alloc, fd.binding_name, n);
            },
            .Class => |cd| {
                // Record the declared class so the `fromInteger` literal
                // rewrite can detect a visible `Num` even under
                // `NoImplicitPrelude` (#904).
                try env.visible_class_names.put(env.alloc, cd.class_name, {});
                // Register class name in scope, reusing the existing
                // name if already bound (e.g. from populateBuiltins for
                // well-known classes like Eq, Ord, Show).
                if (!env.scope.boundInCurrentFrame(cd.class_name)) {
                    const n = env.freshName(cd.class_name);
                    try env.scope.bind(cd.class_name, n);
                    try top_names.put(env.alloc, cd.class_name, n);
                }
                // Register method names in scope too (for default implementations).
                for (cd.methods) |m| {
                    if (!env.scope.boundInCurrentFrame(m.name)) {
                        const mn = env.freshName(m.name);
                        try env.scope.bind(m.name, mn);
                    }
                }
            },
            .Data => |dd| try collectConstructorBinders(env, &top_names, dd.constructors),
            // A `newtype` is, for naming purposes, a single-constructor data
            // type: bind its one constructor (and any record selector) exactly
            // as `data` would.  See `renameDecl` for the body lowering.
            .Newtype => |nd| try collectConstructorBinders(env, &top_names, &.{nd.constructor}),
            else => {}, // type decls: skip binder extraction
        }
    }

    // ── Pass 2: rename declaration bodies ──────────────────────────────
    var rdecls = std.ArrayListUnmanaged(RDecl).empty;
    for (module.declarations) |decl| {
        if (try renameDecl(decl, env, &top_names)) |rd| {
            try rdecls.append(env.alloc, rd);
        }
    }

    return RenamedModule{
        .module_name = module.module_name,
        .declarations = try rdecls.toOwnedSlice(env.alloc),
        .span = module.span,
    };
}

/// Pass-1 binder collection shared by `data` and `newtype` declarations:
/// bind each constructor name (rebinding shadowed Prelude built-ins) and any
/// record field selectors into the top-level scope.
fn collectConstructorBinders(
    env: *RenameEnv,
    top_names: *std.StringHashMapUnmanaged(Name),
    constructors: []const ast.ConDecl,
) RenameError!void {
    for (constructors) |con| {
        if (env.scope.boundInCurrentFrame(con.name)) {
            const existing = env.scope.lookup(con.name).?;
            if (!env.isShadowable(existing)) {
                // Genuine duplicate constructor definition.
                const msg = try std.fmt.allocPrint(env.alloc, "duplicate definition: `{s}`", .{con.name});
                try env.diags.emit(env.alloc, .{
                    .severity = .@"error",
                    .code = .duplicate_definition,
                    .span = con.span,
                    .message = msg,
                });
            } else {
                // Shadowing a Prelude built-in constructor — rebind to the
                // user's definition (same base name, fresh unique). This
                // allows data Bool = False | True to shadow the Prelude's
                // True/False built-ins without a duplicate error.
                const cn = env.freshName(con.name);
                try env.scope.bind(con.name, cn);
                try top_names.put(env.alloc, con.name, cn);
            }
        } else {
            const cn = env.freshName(con.name);
            try env.scope.bind(con.name, cn);
            try top_names.put(env.alloc, con.name, cn);
        }
        // Register record field selectors for this constructor
        // For data Point = Point { x :: Int }, register 'x' in scope
        // See Haskell 2010 §4.2.1 and issue #310
        var field_order = std.ArrayListUnmanaged([]const u8).empty;
        for (con.fields) |field| {
            if (field == .Record) {
                const field_name = field.Record.name;
                try field_order.append(env.alloc, field_name);
                if (!env.scope.boundInCurrentFrame(field_name)) {
                    const selector_name = env.freshName(field_name);
                    try env.scope.bind(field_name, selector_name);
                    try top_names.put(env.alloc, field_name, selector_name);
                }
            }
        }
        // Record the field declaration order so Pass 2 can desugar
        // record construction / update / pattern syntax into positional
        // constructor applications and patterns.
        if (field_order.items.len > 0) {
            try env.con_field_order.put(
                env.alloc,
                con.name,
                try field_order.toOwnedSlice(env.alloc),
            );
        }
    }
}

/// Rename a `data`/`newtype` declaration body into an `RDecl.DataDecl`.
/// `type_name` is the source name of the type constructor (used for the
/// duplicate-field diagnostic); `constructors` is its constructor list
/// (exactly one for a `newtype`).
fn renameDataLikeDecl(
    env: *RenameEnv,
    type_name: []const u8,
    tyvars: []const []const u8,
    constructors: []const ast.ConDecl,
    span: SourceSpan,
) RenameError!?RDecl {
    const data_name = env.scope.lookup(type_name) orelse env.freshName(type_name);
    var rcons = std.ArrayListUnmanaged(RConDecl).empty;
    var selectors = std.StringHashMapUnmanaged(RSelectorInfo){};

    // Validate that field names are unique across all constructors.
    // Haskell 2010 §4.2.1: fields with the same name across constructors
    // of a single type are not allowed.
    var field_names = std.StringHashMapUnmanaged([]const u8){};
    defer field_names.deinit(env.alloc);
    for (constructors) |con| {
        for (con.fields) |field| {
            if (field == .Record) {
                const field_name = field.Record.name;
                if (field_names.get(field_name)) |_| {
                    const msg = try std.fmt.allocPrint(
                        env.alloc,
                        "duplicate field name `{s}` in data type `{s}`",
                        .{ field_name, type_name },
                    );
                    try env.diags.emit(env.alloc, .{
                        .severity = .@"error",
                        .code = .duplicate_definition,
                        .span = con.span,
                        .message = msg,
                    });
                } else {
                    try field_names.put(env.alloc, field_name, field_name);
                }
            }
        }
    }

    for (constructors) |con| {
        const con_name = env.scope.lookup(con.name) orelse env.freshName(con.name);
        // We keep field definitions as-is because ast.FieldDecl handles the un-renamable type ASTs
        // just fine (types are mostly checked dynamically during infer or resolved later).
        try rcons.append(env.alloc, .{
            .name = con_name,
            .fields = con.fields,
            .span = con.span,
        });

        // Record record field selectors for the typechecker
        // For data Point = Point { x :: Int }, record 'x' -> (selector_name, Int)
        // See Haskell 2010 §4.2.1 and issue #310
        for (con.fields) |field| {
            if (field == .Record) {
                const field_name = field.Record.name;
                const selector_name = env.scope.lookup(field_name) orelse continue;
                // Don't overwrite if already present (multiple constructors with same field is invalid)
                try selectors.put(env.alloc, field_name, .{
                    .name = selector_name,
                    .field_type = field.Record.type,
                });
            }
        }
    }

    return RDecl{ .DataDecl = .{
        .name = data_name,
        .tyvars = tyvars,
        .constructors = try rcons.toOwnedSlice(env.alloc),
        .span = span,
        .selectors = selectors,
    } };
}

// ── Declaration renaming ───────────────────────────────────────────────

fn renameDecl(
    decl: ast.Decl,
    env: *RenameEnv,
    top_names: *std.StringHashMapUnmanaged(Name),
) RenameError!?RDecl {
    _ = top_names;
    return switch (decl) {
        .FunBind => |fb| blk: {
            // The name was already bound in pass 1; look it up.
            const name = env.scope.lookup(fb.name) orelse env.freshName(fb.name);
            var equations = std.ArrayListUnmanaged(RMatch).empty;
            for (fb.equations) |eq| {
                try equations.append(env.alloc, try renameMatch(eq, env, fb.span));
            }
            break :blk RDecl{ .FunBind = .{
                .name = name,
                .equations = try equations.toOwnedSlice(env.alloc),
                .span = fb.span,
            } };
        },
        .PatBind => |pb| blk: {
            const rpat = try renamePat(pb.pattern, env);
            const rwhere = try renameWhereClause(pb.where_clause, env);
            const rrhs = try renameRhs(pb.rhs, env, pb.span);
            break :blk RDecl{ .PatBind = .{
                .pattern = rpat,
                .rhs = if (rwhere) |wc| wrapRhsWithLet(env.alloc, rrhs, wc) else rrhs,
                .span = pb.span,
            } };
        },
        .TypeSig => |ts| blk: {
            var rnames = std.ArrayListUnmanaged(Name).empty;
            for (ts.names) |src_name| {
                // Type signature names refer to already-bound top-level binders.
                const dummy_span = ts.span;
                const n = try env.resolve(src_name, dummy_span);
                try rnames.append(env.alloc, n);
            }
            break :blk RDecl{ .TypeSig = .{
                .names = try rnames.toOwnedSlice(env.alloc),
                .type = ts.type,
                .span = ts.span,
            } };
        },
        .Class => |cd| blk: {
            // Class name was already bound in pass 1; look it up.
            const class_name = env.scope.lookup(cd.class_name) orelse env.freshName(cd.class_name);

            // Single type variable for the class (Haskell 2010 §4.2).
            if (cd.tyvars.len != 1) {
                const msg = try std.fmt.allocPrint(
                    env.alloc,
                    "class `{s}` must have exactly one type variable",
                    .{cd.class_name},
                );
                try env.diags.emit(env.alloc, .{
                    .severity = .@"error",
                    .code = .type_error,
                    .span = cd.span,
                    .message = msg,
                });
                // Use a synthetic variable to continue.
            }
            const tyvar_name = if (cd.tyvars.len >= 1) cd.tyvars[0] else "a";
            const tyvar = env.freshName(tyvar_name);

            // Rename superclass constraints.
            var ras = std.ArrayListUnmanaged(RAssertion).empty;
            if (cd.context) |ctx_| {
                for (ctx_.constraints) |assertion| {
                    const class_n = try env.resolve(assertion.class_name, cd.span);
                    try ras.append(env.alloc, .{
                        .class_name = class_n,
                        .types = assertion.types,
                    });
                }
            }

            // Rename methods.
            var rms = std.ArrayListUnmanaged(RClassMethod).empty;
            for (cd.methods) |m| {
                const method_name = env.scope.lookup(m.name) orelse env.freshName(m.name);
                const default_impl: ?[]const RMatch = if (m.default_implementation) |defs| impl_blk: {
                    var renames = std.ArrayListUnmanaged(RMatch).empty;
                    for (defs) |def| {
                        try renames.append(env.alloc, try renameMatch(def, env, cd.span));
                    }
                    break :impl_blk try renames.toOwnedSlice(env.alloc);
                } else null;
                try rms.append(env.alloc, .{
                    .name = method_name,
                    .type = m.type,
                    .default_impl = default_impl,
                });
            }

            break :blk RDecl{ .ClassDecl = .{
                .name = class_name,
                .tyvar = tyvar,
                .superclasses = try ras.toOwnedSlice(env.alloc),
                .methods = try rms.toOwnedSlice(env.alloc),
                .span = cd.span,
            } };
        },
        .Instance => |inst| blk: {
            // Decompose the instance head (e.g. App(Con("Eq"), Con("Int")))
            // into a class name and an instance type.
            const decomposed = decomposeInstanceHead(inst.constructor_type) orelse {
                try env.diags.emit(env.alloc, .{
                    .severity = .@"error",
                    .code = .parse_error,
                    .span = inst.span,
                    .message = "invalid instance head: expected 'Class Type'",
                });
                break :blk null;
            };
            const class_name = try env.resolve(decomposed.class_name, inst.span);
            const instance_type = decomposed.instance_type;

            // Rename context constraints.
            var ras = std.ArrayListUnmanaged(RAssertion).empty;
            if (inst.context) |ctx_| {
                for (ctx_.constraints) |assertion| {
                    const class_n = try env.resolve(assertion.class_name, inst.span);
                    try ras.append(env.alloc, .{
                        .class_name = class_n,
                        .types = assertion.types,
                    });
                }
            }

            // Rename instance bindings.
            var rbs = std.ArrayListUnmanaged(RInstanceBinding).empty;
            for (inst.bindings) |fb| {
                const binding_name = env.scope.lookup(fb.name) orelse env.freshName(fb.name);
                var reqs = std.ArrayListUnmanaged(RMatch).empty;
                for (fb.equations) |eq| {
                    try reqs.append(env.alloc, try renameMatch(eq, env, fb.span));
                }
                try rbs.append(env.alloc, .{
                    .name = binding_name,
                    .equations = try reqs.toOwnedSlice(env.alloc),
                    .span = fb.span,
                });
            }

            break :blk RDecl{ .InstanceDecl = .{
                .class_name = class_name,
                .instance_type = instance_type,
                .context = try ras.toOwnedSlice(env.alloc),
                .bindings = try rbs.toOwnedSlice(env.alloc),
                .overlap = inst.overlap,
                .span = inst.span,
            } };
        },
        .Data => |dd| try renameDataLikeDecl(env, dd.name, dd.tyvars, dd.constructors, dd.span),
        // A `newtype N = C t` is treated as the single-constructor data type
        // `data N = C t` throughout the rest of the pipeline (typechecker,
        // desugaring, codegen).  Haskell 2010 distinguishes the two only by
        // wrapper strictness and `coerce`; modelling that distinction is left
        // to the newtype-coercion work tracked separately (#705).
        .Newtype => |nd| try renameDataLikeDecl(env, nd.name, nd.tyvars, &.{nd.constructor}, nd.span),
        .Foreign => |fd| blk: {
            // `prim` (GRIN PrimOps) and `ccall` (RTS C calls, #536) are
            // supported; other conventions (capi, stdcall, …) are deferred.
            const convention: ForeignConvention = if (std.mem.eql(u8, fd.calling_convention, "prim"))
                .prim
            else if (std.mem.eql(u8, fd.calling_convention, "ccall"))
                .ccall
            else {
                const msg = try std.fmt.allocPrint(
                    env.alloc,
                    "unsupported foreign calling convention: `{s}` (only `prim` and `ccall` are supported)",
                    .{fd.calling_convention},
                );
                try env.diags.emit(env.alloc, .{
                    .severity = .@"error",
                    .code = .parse_error,
                    .span = fd.span,
                    .message = msg,
                });
                break :blk null;
            };
            const name = env.scope.lookup(fd.binding_name) orelse env.freshName(fd.binding_name);
            break :blk RDecl{ .ForeignPrim = .{
                .name = name,
                .primop_name = fd.foreign_name,
                .type = fd.type,
                .convention = convention,
                .span = fd.span,
            } };
        },
        else => null,
    };
}

// ── Instance head decomposition ────────────────────────────────────────

/// Decompose an instance head type (e.g. `App(Con("Eq"), Con("Int"))`) into
/// the class name string and the instance type. Handles simple applications
/// like `Eq Int`, `Eq [a]`, `Eq (Maybe a)`.
fn decomposeInstanceHead(ty: ast.Type) ?struct { class_name: []const u8, instance_type: ast.Type } {
    switch (ty) {
        // Type application: `Eq Int` → App([Con("Eq"), Con("Int")])
        // The first element is the class name, the rest form the instance type.
        .App => |parts| {
            if (parts.len < 2) return null;
            // The first element should be the class name (a bare Con).
            const class_name = switch (parts[0].*) {
                .Con => |con| con.name,
                else => return null,
            };
            // For simple instances like `Eq Int`, the instance type is parts[1].
            // For multi-param instances like `Eq (Maybe a)`, parts[1] is the full type.
            if (parts.len == 2) {
                return .{
                    .class_name = class_name,
                    .instance_type = parts[1].*,
                };
            }
            // Multi-arg: reconstruct as nested App (not yet needed but safe).
            return .{
                .class_name = class_name,
                .instance_type = .{ .App = parts[1..] },
            };
        },
        // Bare constructor with no type argument is invalid.
        // Catches malformed instances like `instance ShowIt where ...`.
        .Con => return null,
        else => return null,
    }
}

// ── Match / RHS renaming ───────────────────────────────────────────────

fn renameMatch(match: ast.Match, env: *RenameEnv, fallback: SourceSpan) RenameError!RMatch {
    try env.scope.push();
    defer env.scope.pop();

    var pats = std.ArrayListUnmanaged(RPat).empty;
    for (match.patterns) |p| {
        try pats.append(env.alloc, try renamePat(p, env));
    }

    // Haskell 2010 §4.4.3: where-clause bindings are in scope for the RHS.
    // We translate  f p = rhs where { decls }  into  f p = let { decls } in rhs
    // so that downstream passes (typechecker, desugarer) handle them as normal
    // let-bindings with no additional machinery.
    const match_fallback = if (isValidSpan(match.span)) match.span else fallback;
    const rwhere = try renameWhereClause(match.where_clause, env);
    const rrhs = try renameRhs(match.rhs, env, match_fallback);

    return RMatch{
        .patterns = try pats.toOwnedSlice(env.alloc),
        .rhs = if (rwhere) |wc| wrapRhsWithLet(env.alloc, rrhs, wc) else rrhs,
        .span = match.span,
    };
}

/// Rename a where-clause's declarations and bring their names into scope.
/// Returns null if the where-clause is absent.
fn renameWhereClause(
    where_clause: ?[]const ast.Decl,
    env: *RenameEnv,
) RenameError!?[]const RDecl {
    const wc = where_clause orelse return null;

    // Pre-bind all FunBind and PatBind names (mutual recursion within where).
    for (wc) |d| {
        switch (d) {
            .FunBind => |fb| {
                const n = env.freshName(fb.name);
                try env.scope.bind(fb.name, n);
            },
            .PatBind => |pb| {
                // Simple pattern bindings (e.g. x = 42) define a variable.
                if (pb.pattern == .Var) {
                    const n = env.freshName(pb.pattern.Var.name);
                    try env.scope.bind(pb.pattern.Var.name, n);
                }
            },
            else => {},
        }
    }

    // Rename the declarations.
    var rdecls = std.ArrayListUnmanaged(RDecl).empty;
    var top: std.StringHashMapUnmanaged(Name) = .{};
    defer top.deinit(env.alloc);
    for (wc) |d| {
        if (try renameDecl(d, env, &top)) |rd| {
            try rdecls.append(env.alloc, rd);
        }
    }
    return try rdecls.toOwnedSlice(env.alloc);
}

/// Wrap a renamed RHS with a let-expression for where-clause bindings.
fn wrapRhsWithLet(alloc: std.mem.Allocator, rhs: RRhs, binds: []const RDecl) RRhs {
    return switch (rhs) {
        .UnGuarded => |e| RRhs{ .UnGuarded = wrapExprWithLet(alloc, e, binds) },
        .Guarded => |grhs_list| guarded_blk: {
            // Each guarded RHS expression gets wrapped with the where-clause
            // bindings, so the typechecker and desugarer see them as lets.
            var new_grhs = std.ArrayListUnmanaged(RGuardedRhs).empty;
            for (grhs_list) |g| {
                new_grhs.append(alloc, .{
                    .guards = g.guards,
                    .rhs = wrapExprWithLet(alloc, g.rhs, binds),
                }) catch unreachable;
            }
            break :guarded_blk RRhs{ .Guarded = new_grhs.toOwnedSlice(alloc) catch unreachable };
        },
    };
}

fn wrapExprWithLet(alloc: std.mem.Allocator, expr: RExpr, binds: []const RDecl) RExpr {
    const body = alloc.create(RExpr) catch unreachable;
    body.* = expr;
    return RExpr{ .Let = .{ .binds = binds, .body = body } };
}

fn renameRhs(rhs: ast.Rhs, env: *RenameEnv, fallback: SourceSpan) RenameError!RRhs {
    return switch (rhs) {
        .UnGuarded => |e| RRhs{ .UnGuarded = try renameExpr(e, env, fallback) },
        .Guarded => |grhs_list| guarded_blk: {
            var rgrhs = std.ArrayListUnmanaged(RGuardedRhs).empty;
            for (grhs_list) |g| {
                var guards = std.ArrayListUnmanaged(RGuard).empty;
                for (g.guards) |guard| {
                    switch (guard) {
                        .ExprGuard => |ge| try guards.append(env.alloc, .{ .ExprGuard = try renameExpr(ge, env, fallback) }),
                        .PatGuard => |pg| {
                            // Pattern guard: pat <- expr
                            // Bindings from the pattern are in scope for subsequent guards
                            try env.scope.push();
                            const rpat = try renamePat(pg.pattern, env);
                            const rexpr = try renameExpr(pg.expr, env, fallback);
                            try guards.append(env.alloc, .{ .PatGuard = .{ .pat = rpat, .expr = rexpr } });
                        },
                    }
                }
                const g_rhs = try renameExpr(g.rhs, env, fallback);
                try rgrhs.append(env.alloc, .{
                    .guards = try guards.toOwnedSlice(env.alloc),
                    .rhs = g_rhs,
                });
                // Pop the scope for guards after processing all guards in this guarded rhs
                // The guard bindings are in scope for subsequent guards but not for the rhs
                for (g.guards) |guard| {
                    if (guard == .PatGuard) {
                        env.scope.pop();
                    }
                }
            }
            break :guarded_blk RRhs{ .Guarded = try rgrhs.toOwnedSlice(env.alloc) };
        },
    };
}

// ── Expression renaming ────────────────────────────────────────────────

fn renameExpr(expr: ast.Expr, env: *RenameEnv, fallback: SourceSpan) RenameError!RExpr {
    return switch (expr) {
        .Var => |qn| blk: {
            const n = try env.resolve(qn.name, qn.span);
            break :blk RExpr{ .Var = .{ .name = n, .span = qn.span } };
        },
        .Lit => |l| switch (l) {
            // Overloaded integer literals (Haskell 2010 §6.4.1): a literal `n`
            // denotes `fromInteger n`, giving it type `Num a => a` rather than
            // a monomorphic `Int`.  We rewrite it here into an application of
            // the `fromInteger` class method; the typechecker then emits the
            // `Num a` constraint (keyed to this span) and defaults / solves it,
            // and the desugarer threads the resulting dictionary — all reusing
            // the ordinary class-method machinery, no special cases downstream.
            //
            // Only expression literals are rewritten: literal *patterns* keep
            // their plain `Int` match (overloaded literal patterns tracked in
            // #909), and floating literals stay monomorphic `Double` (#910).
            // The literal argument keeps its `Int` carrier until `Integer`
            // lands (#212); see `fromInteger :: Int -> a` in GHC.Base.
            //
            // Suppressed under `NoImplicitPrelude` (see `overload_int_literals`):
            // there is no boot `Num`/`fromInteger` to type against, so the
            // literal stays a monomorphic `Int` exactly as before #140.
            // Otherwise `resolve` runs even when an explicit Prelude spec
            // hid `fromInteger`, producing E003 rather than a silent Int.
            .Int => |iv| blk: {
                if (!env.overload_int_literals) break :blk RExpr{ .Lit = l };
                const from_integer = try env.resolve("fromInteger", iv.span);
                const fn_r = try env.alloc.create(RExpr);
                fn_r.* = RExpr{ .Var = .{ .name = from_integer, .span = iv.span } };
                const arg_r = try env.alloc.create(RExpr);
                arg_r.* = RExpr{ .Lit = l };
                break :blk RExpr{ .App = .{ .fn_expr = fn_r, .arg_expr = arg_r } };
            },
            else => RExpr{ .Lit = l },
        },
        .App => |a| blk: {
            const fn_r = try env.alloc.create(RExpr);
            fn_r.* = try renameExpr(a.fn_expr.*, env, fallback);
            const arg_r = try env.alloc.create(RExpr);
            arg_r.* = try renameExpr(a.arg_expr.*, env, fallback);
            break :blk RExpr{ .App = .{ .fn_expr = fn_r, .arg_expr = arg_r } };
        },
        .InfixApp => |ia| blk: {
            const left_r = try env.alloc.create(RExpr);
            left_r.* = try renameExpr(ia.left.*, env, fallback);
            const right_r = try env.alloc.create(RExpr);
            right_r.* = try renameExpr(ia.right.*, env, fallback);
            const op_name = try env.resolve(ia.op.name, ia.op.span);
            break :blk RExpr{ .InfixApp = .{
                .left = left_r,
                .op = op_name,
                .op_span = ia.op.span,
                .right = right_r,
            } };
        },
        .LeftSection => |ls| {
            // (e op)  ≡  \$sec_arg -> e op $sec_arg     (Haskell 2010 §3.5)
            const lam = try buildSectionLambda(env, ls.expr.*, ls.op, .left);
            return try renameExpr(lam, env, fallback);
        },
        .RightSection => |rs| {
            // (op e)  ≡  \$sec_arg -> $sec_arg op e     (Haskell 2010 §3.5)
            const lam = try buildSectionLambda(env, rs.expr.*, rs.op, .right);
            return try renameExpr(lam, env, fallback);
        },
        .Lambda => |lam| blk: {
            try env.scope.push();
            defer env.scope.pop();
            var params = std.ArrayListUnmanaged(Name).empty;
            var param_spans = std.ArrayListUnmanaged(SourceSpan).empty;
            for (lam.patterns) |p| {
                try collectPatBindersToScope(p, env, &params, &param_spans);
            }
            const body_r = try env.alloc.create(RExpr);
            body_r.* = try renameExpr(lam.body.*, env, fallback);
            break :blk RExpr{ .Lambda = .{
                .params = try params.toOwnedSlice(env.alloc),
                .param_spans = try param_spans.toOwnedSlice(env.alloc),
                .body = body_r,
            } };
        },
        .Let => |let| blk: {
            try env.scope.push();
            defer env.scope.pop();
            // Bind all let-binders first (mutual recursion within let).
            for (let.binds) |d| {
                switch (d) {
                    .FunBind => |fb| {
                        const n = env.freshName(fb.name);
                        try env.scope.bind(fb.name, n);
                    },
                    else => {},
                }
            }
            var rdecls = std.ArrayListUnmanaged(RDecl).empty;
            var top: std.StringHashMapUnmanaged(Name) = .{};
            defer top.deinit(env.alloc);
            for (let.binds) |d| {
                if (try renameDecl(d, env, &top)) |rd| {
                    try rdecls.append(env.alloc, rd);
                }
            }
            const body_r = try env.alloc.create(RExpr);
            body_r.* = try renameExpr(let.body.*, env, fallback);
            break :blk RExpr{ .Let = .{
                .binds = try rdecls.toOwnedSlice(env.alloc),
                .body = body_r,
            } };
        },
        .Case => |c| blk: {
            const scr_r = try env.alloc.create(RExpr);
            scr_r.* = try renameExpr(c.scrutinee.*, env, fallback);
            var alts = std.ArrayListUnmanaged(RAlt).empty;
            for (c.alts) |alt| {
                try alts.append(env.alloc, try renameAlt(alt, env, fallback));
            }
            break :blk RExpr{ .Case = .{
                .scrutinee = scr_r,
                .alts = try alts.toOwnedSlice(env.alloc),
            } };
        },
        .If => |i| blk: {
            // Desugar if-then-else into case on True/False here in the
            // renamer, where the correct constructor names are in scope.
            // This is what GHC does: Bool is not special, and the
            // desugarer/Core never needs to know about it.
            //
            //   if c then t else e
            //   ==>
            //   case c of { True -> t; False -> e }
            const cond_r = try env.alloc.create(RExpr);
            cond_r.* = try renameExpr(i.condition.*, env, fallback);
            const then_r = try renameExpr(i.then_expr.*, env, fallback);
            const else_r = try renameExpr(i.else_expr.*, env, fallback);

            const span = bestExprSpan(i.condition.*, fallback);

            // Resolve True/False via the standard `resolve` path so that
            // a missing Bool (e.g. under NoImplicitPrelude) produces a
            // proper `unbound_variable` diagnostic instead of crashing.
            const true_name = try env.resolve("True", span);
            const false_name = try env.resolve("False", span);

            var alts = try env.alloc.alloc(RAlt, 2);
            alts[0] = .{
                .pattern = .{ .Con = .{ .name = true_name, .con_span = span, .args = &.{} } },
                .rhs = .{ .UnGuarded = then_r },
                .span = span,
            };
            alts[1] = .{
                .pattern = .{ .Con = .{ .name = false_name, .con_span = span, .args = &.{} } },
                .rhs = .{ .UnGuarded = else_r },
                .span = span,
            };

            break :blk RExpr{ .Case = .{
                .scrutinee = cond_r,
                .alts = alts,
            } };
        },
        .Do => |stmts| blk: {
            // Haskell 2010 §3.14 only uses `>>=` for a non-final generator
            // and `>>` for a non-final qualifier/statement.  A single final
            // statement or a `let` statement needs neither, so resolve only
            // the operators this block's translation actually mentions.
            var needs_bind = false;
            var needs_then = false;
            for (stmts, 0..) |stmt, i| {
                if (stmts.len > 0 and i + 1 == stmts.len) continue;
                switch (stmt) {
                    .Generator => needs_bind = true,
                    .Qualifier, .Stmt => needs_then = true,
                    .LetStmt => {},
                }
            }

            // Scan for the first usable statement span, falling back to the
            // enclosing declaration/statement span for empty containers
            // (e.g. `do { (); () }`), so diagnostics never carry invalid
            // file/line positions.
            const do_span = firstValidStmtSpan(stmts, fallback);
            const bind_name: ?Name = if (!needs_bind)
                null
            else if (env.wired_prelude_fallback)
                env.scope.lookup(">>=") orelse Known.Fn.bind
            else
                try env.resolve(">>=", do_span);
            const then_name: ?Name = if (!needs_then)
                null
            else if (env.wired_prelude_fallback)
                env.scope.lookup(">>") orelse Known.Fn.then
            else
                try env.resolve(">>", do_span);

            try env.scope.push();
            defer env.scope.pop();
            var rstmts = std.ArrayListUnmanaged(RStmt).empty;
            for (stmts) |stmt| {
                try rstmts.append(env.alloc, try renameStmt(stmt, env, do_span));
            }
            break :blk RExpr{ .Do = .{
                .stmts = try rstmts.toOwnedSlice(env.alloc),
                .bind_name = bind_name,
                .then_name = then_name,
                .evidence_unique = env.freshName("do").unique,
            } };
        },
        .Tuple => |elems| blk: {
            var relems = std.ArrayListUnmanaged(RExpr).empty;
            for (elems) |e| try relems.append(env.alloc, try renameExpr(e, env, fallback));
            break :blk RExpr{ .Tuple = try relems.toOwnedSlice(env.alloc) };
        },
        .List => |elems| blk: {
            var relems = std.ArrayListUnmanaged(RExpr).empty;
            for (elems) |e| try relems.append(env.alloc, try renameExpr(e, env, fallback));
            break :blk RExpr{ .List = try relems.toOwnedSlice(env.alloc) };
        },
        .TypeAnn => |ta| blk: {
            const expr_r = try env.alloc.create(RExpr);
            expr_r.* = try renameExpr(ta.expr.*, env, fallback);
            break :blk RExpr{ .TypeAnn = .{ .expr = expr_r, .type = ta.type } };
        },
        .TypeApp => |ta| blk: {
            const fn_r = try env.alloc.create(RExpr);
            fn_r.* = try renameExpr(ta.fn_expr.*, env, fallback);
            break :blk RExpr{ .TypeApp = .{ .fn_expr = fn_r, .type = ta.type, .span = ta.span } };
        },
        .Negate => |e| {
            // -e  ≡  negate e   (Haskell 2010 §3.4)
            const e_p = try env.alloc.create(ast.Expr);
            e_p.* = e.*;
            const span = bestExprSpan(e.*, fallback);
            const negate_var_p = try env.alloc.create(ast.Expr);
            negate_var_p.* = .{ .Var = .{ .name = "negate", .span = span } };
            const app = ast.Expr{ .App = .{ .fn_expr = negate_var_p, .arg_expr = e_p } };
            return try renameExpr(app, env, fallback);
        },
        .Paren => |e| blk: {
            const r = try env.alloc.create(RExpr);
            r.* = try renameExpr(e.*, env, fallback);
            break :blk RExpr{ .Paren = r };
        },
        .EnumFrom => |e| blk: {
            const from_r = try env.alloc.create(RExpr);
            from_r.* = try renameExpr(e.from.*, env, fallback);
            const fn_name = try env.resolve("enumFrom", e.span);
            break :blk RExpr{ .EnumFrom = .{ .from = from_r, .fn_name = fn_name, .span = e.span } };
        },
        .EnumFromThen => |e| blk: {
            const from_r = try env.alloc.create(RExpr);
            from_r.* = try renameExpr(e.from.*, env, fallback);
            const then_r = try env.alloc.create(RExpr);
            then_r.* = try renameExpr(e.then.*, env, fallback);
            const fn_name = try env.resolve("enumFromThen", e.span);
            break :blk RExpr{ .EnumFromThen = .{ .from = from_r, .then = then_r, .fn_name = fn_name, .span = e.span } };
        },
        .EnumFromTo => |e| blk: {
            const from_r = try env.alloc.create(RExpr);
            from_r.* = try renameExpr(e.from.*, env, fallback);
            const to_r = try env.alloc.create(RExpr);
            to_r.* = try renameExpr(e.to.*, env, fallback);
            const fn_name = try env.resolve("enumFromTo", e.span);
            break :blk RExpr{ .EnumFromTo = .{ .from = from_r, .to = to_r, .fn_name = fn_name, .span = e.span } };
        },
        .EnumFromThenTo => |e| blk: {
            const from_r = try env.alloc.create(RExpr);
            from_r.* = try renameExpr(e.from.*, env, fallback);
            const then_r = try env.alloc.create(RExpr);
            then_r.* = try renameExpr(e.then.*, env, fallback);
            const to_r = try env.alloc.create(RExpr);
            to_r.* = try renameExpr(e.to.*, env, fallback);
            const fn_name = try env.resolve("enumFromThenTo", e.span);
            break :blk RExpr{ .EnumFromThenTo = .{ .from = from_r, .then = then_r, .to = to_r, .fn_name = fn_name, .span = e.span } };
        },
        .RecordCon => |rc| blk: {
            // Desugar record construction `Con { f = e, ... }` into a
            // positional constructor application `Con e0 e1 ...`, with the
            // field expressions reordered into the constructor's declaration
            // order.  This lets the typechecker and desugarer treat it as an
            // ordinary constructor application — no record-specific handling
            // is needed downstream.  Mirrors how list comprehensions are
            // desugared in the renamer.
            const con_name = try env.resolve(rc.con.name, rc.con.span);

            const field_order = env.con_field_order.get(rc.con.name) orelse {
                const msg = try std.fmt.allocPrint(
                    env.alloc,
                    "`{s}` is not a record constructor",
                    .{rc.con.name},
                );
                try env.diags.emit(env.alloc, .{
                    .severity = .@"error",
                    .code = .type_error,
                    .span = rc.con.span,
                    .message = msg,
                });
                break :blk RExpr{ .Var = .{ .name = con_name, .span = rc.con.span } };
            };

            // Map each named field to its provided expression, flagging
            // unknown and duplicate fields.
            var provided = std.StringHashMapUnmanaged(ast.Expr){};
            defer provided.deinit(env.alloc);
            for (rc.fields) |f| {
                var known = false;
                for (field_order) |fo| {
                    if (std.mem.eql(u8, fo, f.field_name)) {
                        known = true;
                        break;
                    }
                }
                if (!known) {
                    const msg = try std.fmt.allocPrint(
                        env.alloc,
                        "`{s}` has no field `{s}`",
                        .{ rc.con.name, f.field_name },
                    );
                    try env.diags.emit(env.alloc, .{
                        .severity = .@"error",
                        .code = .type_error,
                        .span = rc.con.span,
                        .message = msg,
                    });
                    continue;
                }
                const gop = try provided.getOrPut(env.alloc, f.field_name);
                if (gop.found_existing) {
                    const msg = try std.fmt.allocPrint(
                        env.alloc,
                        "duplicate field `{s}` in record construction",
                        .{f.field_name},
                    );
                    try env.diags.emit(env.alloc, .{
                        .severity = .@"error",
                        .code = .type_error,
                        .span = rc.con.span,
                        .message = msg,
                    });
                }
                gop.value_ptr.* = f.expr;
            }

            // Build the application in declaration order.  A missing field is
            // an error (partial record construction is not supported); we fill
            // it with a fresh unbound name so the application stays well-formed
            // for any further checking.
            var app: RExpr = .{ .Var = .{ .name = con_name, .span = rc.con.span } };
            for (field_order) |fname| {
                const arg_r = try env.alloc.create(RExpr);
                if (provided.get(fname)) |arg_ast| {
                    arg_r.* = try renameExpr(arg_ast, env, fallback);
                } else {
                    const msg = try std.fmt.allocPrint(
                        env.alloc,
                        "missing field `{s}` in construction of `{s}`",
                        .{ fname, rc.con.name },
                    );
                    try env.diags.emit(env.alloc, .{
                        .severity = .@"error",
                        .code = .type_error,
                        .span = rc.con.span,
                        .message = msg,
                    });
                    arg_r.* = RExpr{ .Var = .{ .name = env.freshName("_missing_field"), .span = rc.con.span } };
                }
                const fn_r = try env.alloc.create(RExpr);
                fn_r.* = app;
                app = .{ .App = .{ .fn_expr = fn_r, .arg_expr = arg_r } };
            }
            break :blk app;
        },
        .RecordUpdate => |ru| blk: {
            // Desugar record update `p { f = e, ... }` into a case that
            // rebuilds the value, copying the unchanged fields from the matched
            // binders and substituting the updated ones:
            //
            //   case p of OwningCon v0 .. vn -> OwningCon v0 .. e .. vn
            //
            // A single alternative for the owning constructor is enough:
            // updating a value built with a different constructor of the same
            // type is a runtime error in GHC, which the resulting
            // non-exhaustive case reproduces.
            const rec_r = try env.alloc.create(RExpr);
            rec_r.* = try renameExpr(ru.expr.*, env, fallback);

            if (ru.fields.len == 0) {
                const msg = try std.fmt.allocPrint(env.alloc, "empty record update", .{});
                try env.diags.emit(env.alloc, .{
                    .severity = .@"error",
                    .code = .type_error,
                    .span = ru.span,
                    .message = msg,
                });
                break :blk rec_r.*;
            }

            // Find the constructor that owns the first updated field, then map
            // each updated field to its renamed expression (flagging unknown,
            // duplicate, and cross-constructor fields).
            const owner = blk2: {
                var it = env.con_field_order.iterator();
                while (it.next()) |entry| {
                    for (entry.value_ptr.*) |fname| {
                        if (std.mem.eql(u8, fname, ru.fields[0].field_name)) {
                            break :blk2 entry.key_ptr.*;
                        }
                    }
                }
                break :blk2 null;
            } orelse {
                const msg = try std.fmt.allocPrint(
                    env.alloc,
                    "record update field `{s}` does not belong to any record type",
                    .{ru.fields[0].field_name},
                );
                try env.diags.emit(env.alloc, .{
                    .severity = .@"error",
                    .code = .type_error,
                    .span = ru.span,
                    .message = msg,
                });
                break :blk rec_r.*;
            };
            const field_order = env.con_field_order.get(owner).?;
            const con_name = try env.resolve(owner, ru.span);

            var updates = std.StringHashMapUnmanaged(RExpr){};
            defer updates.deinit(env.alloc);
            for (ru.fields) |f| {
                var owned = false;
                for (field_order) |fo| {
                    if (std.mem.eql(u8, fo, f.field_name)) {
                        owned = true;
                        break;
                    }
                }
                if (!owned) {
                    const msg = try std.fmt.allocPrint(
                        env.alloc,
                        "record update fields belong to different constructors (`{s}` is not a field of `{s}`)",
                        .{ f.field_name, owner },
                    );
                    try env.diags.emit(env.alloc, .{
                        .severity = .@"error",
                        .code = .type_error,
                        .span = ru.span,
                        .message = msg,
                    });
                    continue;
                }
                const gop = try updates.getOrPut(env.alloc, f.field_name);
                if (gop.found_existing) {
                    const msg = try std.fmt.allocPrint(
                        env.alloc,
                        "duplicate field `{s}` in record update",
                        .{f.field_name},
                    );
                    try env.diags.emit(env.alloc, .{
                        .severity = .@"error",
                        .code = .type_error,
                        .span = ru.span,
                        .message = msg,
                    });
                }
                gop.value_ptr.* = try renameExpr(f.expr, env, fallback);
            }

            // Pattern binders v0..vn and the rebuilt constructor application.
            const binders = try env.alloc.alloc(RPat, field_order.len);
            var rebuilt: RExpr = .{ .Var = .{ .name = con_name, .span = ru.span } };
            for (field_order, 0..) |fname, i| {
                const v = env.freshName(fname);
                binders[i] = RPat{ .Var = .{ .name = v, .span = ru.span } };

                const arg_r = try env.alloc.create(RExpr);
                if (updates.get(fname)) |upd| {
                    arg_r.* = upd;
                } else {
                    arg_r.* = RExpr{ .Var = .{ .name = v, .span = ru.span } };
                }
                const fn_r = try env.alloc.create(RExpr);
                fn_r.* = rebuilt;
                rebuilt = .{ .App = .{ .fn_expr = fn_r, .arg_expr = arg_r } };
            }

            const alt = RAlt{
                .pattern = RPat{ .Con = .{ .name = con_name, .con_span = ru.span, .args = binders } },
                .rhs = RRhs{ .UnGuarded = rebuilt },
                .span = ru.span,
            };
            break :blk RExpr{ .Case = .{
                .scrutinee = rec_r,
                .alts = try env.alloc.dupe(RAlt, &.{alt}),
            } };
        },
        .Field => |f| blk: {
            const expr_r = try env.alloc.create(RExpr);
            expr_r.* = try renameExpr(f.expr.*, env, fallback);
            break :blk RExpr{ .Field = .{ .expr = expr_r, .field_name = f.field_name, .span = f.span } };
        },
        .ListComp => |lc| {
            // Desugar list comprehensions to `concat`/`map`/`if`/`let` per
            // Haskell 2010 §3.11, then rename the resulting AST.
            const desugared = try desugarListComp(env, lc.expr.*, lc.qualifiers, lc.span);
            return try renameExpr(desugared, env, fallback);
        },
    };
}

// ── List comprehension desugaring ──────────────────────────────────────
//
// Per Haskell 2010 §3.11:
//
//   [ e | ]              = [e]
//   [ e | b, Q ]         = if b then [e | Q] else []
//   [ e | p <- l, Q ]    = concat (map (\v -> case v of { p -> [e|Q]
//                                                       ; _ -> [] }) l)
//   [ e | let decls, Q ] = let decls in [e | Q]
//
// `concat` and `map` come from the Prelude.  For irrefutable patterns the
// wildcard alternative is omitted to keep the desugared output tidy.
fn desugarListComp(
    env: *RenameEnv,
    body: ast.Expr,
    quals: []const ast.Qualifier,
    lc_span: SourceSpan,
) RenameError!ast.Expr {
    if (quals.len == 0) {
        const items = try env.alloc.alloc(ast.Expr, 1);
        items[0] = body;
        return ast.Expr{ .List = items };
    }
    const q = quals[0];
    const rest = quals[1..];
    switch (q) {
        .Generator => |g| {
            const gen_span = bestExprSpan(g.expr, lc_span);

            // Synthesise lambda argument variable.  The name is a string
            // that the user cannot type at source level, so it cannot
            // shadow anything user-written.
            const arg_name: []const u8 = "$listcomp_v";

            const rest_expr = try desugarListComp(env, body, rest, lc_span);

            const alts = blk: {
                if (patternIsIrrefutable(g.pat)) {
                    const arr = try env.alloc.alloc(ast.Alt, 1);
                    arr[0] = .{
                        .pattern = g.pat,
                        .rhs = .{ .UnGuarded = rest_expr },
                        .span = gen_span,
                    };
                    break :blk arr;
                } else {
                    const arr = try env.alloc.alloc(ast.Alt, 2);
                    arr[0] = .{
                        .pattern = g.pat,
                        .rhs = .{ .UnGuarded = rest_expr },
                        .span = gen_span,
                    };
                    arr[1] = .{
                        .pattern = .{ .Wild = gen_span },
                        .rhs = .{ .UnGuarded = ast.Expr{ .List = &.{} } },
                        .span = gen_span,
                    };
                    break :blk arr;
                }
            };

            const scrutinee_p = try env.alloc.create(ast.Expr);
            scrutinee_p.* = .{ .Var = .{ .name = arg_name, .span = gen_span } };
            const case_expr = ast.Expr{ .Case = .{
                .scrutinee = scrutinee_p,
                .alts = alts,
            } };

            const lambda_body_p = try env.alloc.create(ast.Expr);
            lambda_body_p.* = case_expr;
            const lambda_pats = try env.alloc.alloc(ast.Pattern, 1);
            lambda_pats[0] = .{ .Var = .{ .name = arg_name, .span = gen_span } };
            const lambda_expr = ast.Expr{ .Lambda = .{
                .patterns = lambda_pats,
                .body = lambda_body_p,
            } };

            // map <lambda> <list>
            const map_var_p = try env.alloc.create(ast.Expr);
            map_var_p.* = .{ .Var = .{ .name = "map", .span = gen_span } };
            const lambda_p = try env.alloc.create(ast.Expr);
            lambda_p.* = lambda_expr;
            const map_app1_p = try env.alloc.create(ast.Expr);
            map_app1_p.* = .{ .App = .{ .fn_expr = map_var_p, .arg_expr = lambda_p } };
            const list_arg_p = try env.alloc.create(ast.Expr);
            list_arg_p.* = g.expr;
            const map_app_p = try env.alloc.create(ast.Expr);
            map_app_p.* = .{ .App = .{ .fn_expr = map_app1_p, .arg_expr = list_arg_p } };

            // concat (map ...)
            const concat_var_p = try env.alloc.create(ast.Expr);
            concat_var_p.* = .{ .Var = .{ .name = "concat", .span = gen_span } };
            return ast.Expr{ .App = .{ .fn_expr = concat_var_p, .arg_expr = map_app_p } };
        },
        .Qualifier => |b| {
            const rest_expr = try desugarListComp(env, body, rest, lc_span);

            const cond_p = try env.alloc.create(ast.Expr);
            cond_p.* = b;
            const then_p = try env.alloc.create(ast.Expr);
            then_p.* = rest_expr;
            const else_p = try env.alloc.create(ast.Expr);
            else_p.* = .{ .List = &.{} };
            return ast.Expr{ .If = .{
                .condition = cond_p,
                .then_expr = then_p,
                .else_expr = else_p,
            } };
        },
        .LetQualifier => |decls| {
            // NOTE: a `let` qualifier that binds MULTIPLE bindings currently
            // miscompiles downstream and segfaults at runtime (the layout/parse
            // here is correct; the bug is in the multi-binding Rec lowering path,
            // same family as #664). Tracked in:
            //   https://github.com/adinapoli/rusholme/issues/747
            const rest_expr = try desugarListComp(env, body, rest, lc_span);
            const body_p = try env.alloc.create(ast.Expr);
            body_p.* = rest_expr;
            return ast.Expr{ .Let = .{ .binds = decls, .body = body_p } };
        },
    }
}

fn patternIsIrrefutable(p: ast.Pattern) bool {
    return switch (p) {
        .Var, .Wild => true,
        .AsPar => |a| patternIsIrrefutable(a.pat.*),
        .Paren => |x| patternIsIrrefutable(x.pat.*),
        // Tuples are single-constructor and therefore irrefutable when all
        // components are irrefutable (Haskell 2010 §3.17.2).
        .Tuple => |t| {
            for (t.patterns) |sub| if (!patternIsIrrefutable(sub)) return false;
            return true;
        },
        else => false,
    };
}

// ── Alt / Stmt renaming ────────────────────────────────────────────────

fn renameAlt(alt: ast.Alt, env: *RenameEnv, fallback: SourceSpan) RenameError!RAlt {
    try env.scope.push();
    defer env.scope.pop();
    const rpat = try renamePat(alt.pattern, env);
    const rwhere = try renameWhereClause(alt.where_clause, env);
    const alt_fallback = if (isValidSpan(alt.span)) alt.span else fallback;
    const rrhs = try renameRhs(alt.rhs, env, alt_fallback);
    return RAlt{
        .pattern = rpat,
        .rhs = if (rwhere) |wc| wrapRhsWithLet(env.alloc, rrhs, wc) else rrhs,
        .span = alt.span,
    };
}

fn renameStmt(stmt: ast.Stmt, env: *RenameEnv, fallback: SourceSpan) RenameError!RStmt {
    return switch (stmt) {
        .Generator => |g| blk: {
            const rpat = try renamePat(g.pat, env);
            const rexpr = try renameExpr(g.expr, env, fallback);
            break :blk RStmt{ .Generator = .{ .pat = rpat, .expr = rexpr } };
        },
        .Qualifier => |e| RStmt{ .Qualifier = try renameExpr(e, env, fallback) },
        .Stmt => |e| RStmt{ .Stmt = try renameExpr(e, env, fallback) },
        .LetStmt => |decls| blk: {
            for (decls) |d| {
                if (d == .FunBind) {
                    const n = env.freshName(d.FunBind.name);
                    try env.scope.bind(d.FunBind.name, n);
                }
            }
            var rdecls = std.ArrayListUnmanaged(RDecl).empty;
            var top: std.StringHashMapUnmanaged(Name) = .{};
            defer top.deinit(env.alloc);
            for (decls) |d| {
                if (try renameDecl(d, env, &top)) |rd| {
                    try rdecls.append(env.alloc, rd);
                }
            }
            break :blk RStmt{ .LetStmt = try rdecls.toOwnedSlice(env.alloc) };
        },
    };
}

// ── Pattern renaming ───────────────────────────────────────────────────

/// Rename a pattern, binding newly-introduced variables into the current scope.
fn renamePat(pat: ast.Pattern, env: *RenameEnv) RenameError!RPat {
    return switch (pat) {
        .Var => |v| blk: {
            const n = env.freshName(v.name);
            try env.scope.bind(v.name, n);
            break :blk RPat{ .Var = .{ .name = n, .span = v.span } };
        },
        .Con => |c| blk: {
            const con_name = try env.resolve(c.name.name, c.name.span);
            var args = std.ArrayListUnmanaged(RPat).empty;
            for (c.args) |a| try args.append(env.alloc, try renamePat(a, env));
            break :blk RPat{ .Con = .{
                .name = con_name,
                .con_span = c.name.span,
                .args = try args.toOwnedSlice(env.alloc),
            } };
        },
        .Lit => |l| RPat{ .Lit = l },
        .Wild => |s| RPat{ .Wild = s },
        .AsPar => |ap| blk: {
            const n = env.freshName(ap.name);
            try env.scope.bind(ap.name, n);
            const inner = try env.alloc.create(RPat);
            inner.* = try renamePat(ap.pat.*, env);
            break :blk RPat{ .AsPat = .{ .name = n, .span = ap.name_span, .pat = inner } };
        },
        .Tuple => |t| blk: {
            var rpats = std.ArrayListUnmanaged(RPat).empty;
            for (t.patterns) |p| try rpats.append(env.alloc, try renamePat(p, env));
            break :blk RPat{ .Tuple = try rpats.toOwnedSlice(env.alloc) };
        },
        .List => |l| blk: {
            var rpats = std.ArrayListUnmanaged(RPat).empty;
            for (l.patterns) |p| try rpats.append(env.alloc, try renamePat(p, env));
            break :blk RPat{ .List = try rpats.toOwnedSlice(env.alloc) };
        },
        .InfixCon => |ic| blk: {
            const left_r = try env.alloc.create(RPat);
            left_r.* = try renamePat(ic.left.*, env);
            const right_r = try env.alloc.create(RPat);
            right_r.* = try renamePat(ic.right.*, env);
            const con_name = try env.resolve(ic.con.name, ic.con.span);
            break :blk RPat{ .InfixCon = .{
                .left = left_r,
                .con = con_name,
                .con_span = ic.con.span,
                .right = right_r,
            } };
        },
        .Negate => |n| blk: {
            const r = try env.alloc.create(RPat);
            r.* = try renamePat(n.pat.*, env);
            break :blk RPat{ .Negate = r };
        },
        .Paren => |p| blk: {
            const r = try env.alloc.create(RPat);
            r.* = try renamePat(p.pat.*, env);
            break :blk RPat{ .Paren = r };
        },
        .Bang => |b| blk: {
            // GHC extension, not Haskell 2010 — treat as transparent wrapper.
            const r = try env.alloc.create(RPat);
            r.* = try renamePat(b.pat.*, env);
            break :blk RPat{ .Paren = r };
        },
        .NPlusK => |npk| blk: {
            // Deprecated syntax: treat the name as a plain variable.
            const n = env.freshName(npk.name);
            try env.scope.bind(npk.name, n);
            break :blk RPat{ .Var = .{ .name = n, .span = npk.name_span } };
        },
        .RecPat => |rp| blk: {
            // Desugar a record pattern `Con { f = p, ... }` into a positional
            // constructor pattern, placing each named field pattern at the
            // field's declaration index and filling omitted fields with
            // wildcards.  Field punning (`Con { f }`) binds the field name as a
            // variable.  Like record construction, this lets the rest of the
            // pipeline treat it as an ordinary constructor pattern.
            const con_name = try env.resolve(rp.con.name, rp.con.span);

            const field_order = env.con_field_order.get(rp.con.name) orelse {
                const msg = try std.fmt.allocPrint(
                    env.alloc,
                    "`{s}` is not a record constructor",
                    .{rp.con.name},
                );
                try env.diags.emit(env.alloc, .{
                    .severity = .@"error",
                    .code = .type_error,
                    .span = rp.con.span,
                    .message = msg,
                });
                break :blk RPat{ .Con = .{ .name = con_name, .con_span = rp.con.span, .args = &.{} } };
            };

            // Index the supplied field patterns by name, flagging unknown and
            // duplicate fields.
            var provided = std.StringHashMapUnmanaged(ast.FieldPattern){};
            defer provided.deinit(env.alloc);
            for (rp.fields) |f| {
                var known = false;
                for (field_order) |fo| {
                    if (std.mem.eql(u8, fo, f.field_name)) {
                        known = true;
                        break;
                    }
                }
                if (!known) {
                    const msg = try std.fmt.allocPrint(
                        env.alloc,
                        "`{s}` has no field `{s}`",
                        .{ rp.con.name, f.field_name },
                    );
                    try env.diags.emit(env.alloc, .{
                        .severity = .@"error",
                        .code = .type_error,
                        .span = rp.con.span,
                        .message = msg,
                    });
                    continue;
                }
                const gop = try provided.getOrPut(env.alloc, f.field_name);
                if (gop.found_existing) {
                    const msg = try std.fmt.allocPrint(
                        env.alloc,
                        "duplicate field `{s}` in record pattern",
                        .{f.field_name},
                    );
                    try env.diags.emit(env.alloc, .{
                        .severity = .@"error",
                        .code = .type_error,
                        .span = rp.con.span,
                        .message = msg,
                    });
                }
                gop.value_ptr.* = f;
            }

            // Build the positional argument patterns in declaration order.
            const args = try env.alloc.alloc(RPat, field_order.len);
            for (field_order, 0..) |fname, i| {
                if (provided.get(fname)) |fp| {
                    if (fp.pat) |p| {
                        args[i] = try renamePat(p, env);
                    } else {
                        // Field pun: `Con { f }` is `Con { f = f }`.
                        const n = env.freshName(fname);
                        try env.scope.bind(fname, n);
                        args[i] = RPat{ .Var = .{ .name = n, .span = rp.span } };
                    }
                } else {
                    args[i] = RPat{ .Wild = rp.span };
                }
            }

            break :blk RPat{ .Con = .{ .name = con_name, .con_span = rp.con.span, .args = args } };
        },
    };
}

// ── Helpers ────────────────────────────────────────────────────────────

/// A source-name/Name pair produced by binder collection.
const PatBinder = struct { src: []const u8, name: Name };

/// Collect all variable binders introduced by `pat` (without binding them
/// into the scope).  Used during top-level pass 1 for PatBind declarations.
fn collectPatBinders(
    pat: ast.Pattern,
    env: *RenameEnv,
    out: *std.ArrayListUnmanaged(PatBinder),
) RenameError!void {
    switch (pat) {
        .Var => |v| {
            const n = env.freshName(v.name);
            try env.scope.bind(v.name, n);
            try out.append(env.alloc, .{ .src = v.name, .name = n });
        },
        .Con => |c| for (c.args) |a| try collectPatBinders(a, env, out),
        .AsPar => |ap| {
            const n = env.freshName(ap.name);
            try env.scope.bind(ap.name, n);
            try out.append(env.alloc, .{ .src = ap.name, .name = n });
            try collectPatBinders(ap.pat.*, env, out);
        },
        .Tuple => |t| for (t.patterns) |p| try collectPatBinders(p, env, out),
        .List => |l| for (l.patterns) |p| try collectPatBinders(p, env, out),
        .InfixCon => |ic| {
            try collectPatBinders(ic.left.*, env, out);
            try collectPatBinders(ic.right.*, env, out);
        },
        .Negate => |n| try collectPatBinders(n.pat.*, env, out),
        .Paren => |p| try collectPatBinders(p.pat.*, env, out),
        .Bang => |b| try collectPatBinders(b.pat.*, env, out),
        .RecPat => |rp| {
            for (rp.fields) |f| {
                if (f.pat) |p| {
                    try collectPatBinders(p, env, out);
                } else {
                    // Field pun: the field name is bound as a variable
                    const n = env.freshName(f.field_name);
                    try env.scope.bind(f.field_name, n);
                    try out.append(env.alloc, .{ .src = f.field_name, .name = n });
                }
            }
        },
        .Lit, .Wild, .NPlusK => {},
    }
}

/// Like `collectPatBinders` but binds into scope and collects Names + spans
/// for lambda parameter lists.
fn collectPatBindersToScope(
    pat: ast.Pattern,
    env: *RenameEnv,
    names: *std.ArrayListUnmanaged(Name),
    spans: *std.ArrayListUnmanaged(SourceSpan),
) RenameError!void {
    switch (pat) {
        .Var => |v| {
            const n = env.freshName(v.name);
            try env.scope.bind(v.name, n);
            try names.append(env.alloc, n);
            try spans.append(env.alloc, v.span);
        },
        .Wild => |sp| {
            // Wildcard — bind a synthetic name so the lambda arity is right.
            const n = env.freshName("_");
            try names.append(env.alloc, n);
            try spans.append(env.alloc, sp);
        },
        .Paren => |p| try collectPatBindersToScope(p.pat.*, env, names, spans),
        // Complex patterns in lambda position: rename as a full pattern and
        // just extract any variable binders.
        else => {
            var binders: std.ArrayListUnmanaged(PatBinder) = .empty;
            defer binders.deinit(env.alloc);
            try collectPatBinders(pat, env, &binders);
            const sp = pat.getSpan();
            for (binders.items) |b| {
                try names.append(env.alloc, b.name);
                try spans.append(env.alloc, sp);
            }
        },
    }
}

// ── Operator section / Negate desugaring helpers ───────────────────────

/// `ast.Expr.getSpan()` panics for span-less container exprs (Do, Tuple,
/// List). Return the expression's span when it can be derived from its
/// contents, or `fallback` when it has no valid child span (e.g. `()`/`[]`).
fn bestExprSpan(e: ast.Expr, fallback: SourceSpan) SourceSpan {
    return safeExprSpan(e, fallback);
}

fn declSpan(decl: ast.Decl) SourceSpan {
    return switch (decl) {
        .TypeSig => |d| d.span,
        .FunBind => |d| d.span,
        .PatBind => |d| d.span,
        .Type => |d| d.span,
        .Data => |d| d.span,
        .Newtype => |d| d.span,
        .Class => |d| d.span,
        .Instance => |d| d.span,
        .Default => |d| d.span,
        .Deriving => |d| d.span,
        .Foreign => |d| d.span,
    };
}

fn stmtSpan(stmt: ast.Stmt, fallback: SourceSpan) SourceSpan {
    return switch (stmt) {
        .Generator => |g| withFallback(
            mergeSpans(safeExprSpan(g.expr, invalidSpan()), g.pat.getSpan()),
            fallback,
        ),
        .Qualifier => |e| safeExprSpan(e, fallback),
        .Stmt => |e| safeExprSpan(e, fallback),
        .LetStmt => |decls| blk: {
            var span = invalidSpan();
            for (decls) |d| span = mergeSpans(span, declSpan(d));
            break :blk withFallback(span, fallback);
        },
    };
}

/// First statement in `stmts` that yields a valid span; otherwise `fallback`.
fn firstValidStmtSpan(stmts: []const ast.Stmt, fallback: SourceSpan) SourceSpan {
    for (stmts) |stmt| {
        const span = stmtSpan(stmt, invalidSpan());
        if (isValidSpan(span)) return span;
    }
    return fallback;
}

fn withFallback(span: SourceSpan, fallback: SourceSpan) SourceSpan {
    return if (isValidSpan(span)) span else fallback;
}

/// Combine two spans, dropping an invalid side rather than merging it into
/// a malformed span (invalid spans carry line/column 0).  If both are
/// valid, this is `SourceSpan.merge`.
fn mergeSpans(a: SourceSpan, b: SourceSpan) SourceSpan {
    if (!isValidSpan(a)) return b;
    if (!isValidSpan(b)) return a;
    return a.merge(b);
}

fn isValidSpan(span: SourceSpan) bool {
    return span.start.isValid() and span.end.isValid();
}

/// Like `ast.Expr.getSpan()`, but derives a span for span-less container
/// expressions (Do/Tuple/List) from their children instead of panicking or
/// returning an invalid span.  `fallback` (the enclosing declaration or
/// statement span) is used only when no child yields a valid span, e.g.
/// `()` / `[]`.
fn safeExprSpan(e: ast.Expr, fallback: SourceSpan) SourceSpan {
    return switch (e) {
        .Var => |q| withFallback(q.span, fallback),
        .Lit => |l| withFallback(l.getSpan(), fallback),
        .App => |a| withFallback(mergeSpans(
            safeExprSpan(a.fn_expr.*, invalidSpan()),
            safeExprSpan(a.arg_expr.*, invalidSpan()),
        ), fallback),
        .InfixApp => |a| withFallback(mergeSpans(
            safeExprSpan(a.left.*, invalidSpan()),
            safeExprSpan(a.right.*, invalidSpan()),
        ), fallback),
        .LeftSection => |a| withFallback(mergeSpans(safeExprSpan(a.expr.*, invalidSpan()), a.op.span), fallback),
        .RightSection => |a| withFallback(mergeSpans(a.op.span, safeExprSpan(a.expr.*, invalidSpan())), fallback),
        .Lambda => |l| safeExprSpan(l.body.*, fallback),
        .Let => |l| safeExprSpan(l.body.*, fallback),
        .Case => |c| safeExprSpan(c.scrutinee.*, fallback),
        .If => |i| withFallback(mergeSpans(
            safeExprSpan(i.condition.*, invalidSpan()),
            safeExprSpan(i.else_expr.*, invalidSpan()),
        ), fallback),
        .Do => |stmts| firstValidStmtSpan(stmts, fallback),
        .Tuple => |elems| blk: {
            var span = invalidSpan();
            for (elems) |elem| span = mergeSpans(span, safeExprSpan(elem, invalidSpan()));
            break :blk withFallback(span, fallback);
        },
        .List => |elems| blk: {
            var span = invalidSpan();
            for (elems) |elem| span = mergeSpans(span, safeExprSpan(elem, invalidSpan()));
            break :blk withFallback(span, fallback);
        },
        .EnumFrom => |x| withFallback(x.span, fallback),
        .EnumFromThen => |x| withFallback(x.span, fallback),
        .EnumFromTo => |x| withFallback(x.span, fallback),
        .EnumFromThenTo => |x| withFallback(x.span, fallback),
        .ListComp => |x| withFallback(x.span, fallback),
        .TypeAnn => |a| safeExprSpan(a.expr.*, fallback),
        .TypeApp => |a| withFallback(mergeSpans(safeExprSpan(a.fn_expr.*, invalidSpan()), a.span), fallback),
        .Negate, .Paren => |x| safeExprSpan(x.*, fallback),
        .RecordCon => |r| withFallback(r.con.span, fallback),
        .RecordUpdate => |r| withFallback(r.span, fallback),
        .Field => |f| withFallback(f.span, fallback),
    };
}

fn invalidSpan() SourceSpan {
    return SourceSpan.init(SourcePos.invalid(), SourcePos.invalid());
}

/// Build the synthetic AST lambda corresponding to an operator section
/// (Haskell 2010 §3.5):
///
///   left  : (e op)  ≡  \$sec_arg -> e  op $sec_arg
///   right : (op e)  ≡  \$sec_arg -> $sec_arg op e
///
/// The synthetic lambda parameter name cannot be typed at source level,
/// so it cannot accidentally shadow a user binding.
fn buildSectionLambda(
    env: *RenameEnv,
    section_expr: ast.Expr,
    op: ast.QName,
    side: enum { left, right },
) RenameError!ast.Expr {
    // Uniquify the synthetic parameter so that nested sections do not
    // share a base name in pretty-printed Core/GRIN dumps.
    const arg_name = try std.fmt.allocPrint(
        env.alloc,
        "$sec_arg_{d}",
        .{env.supply.fresh().value},
    );
    // Fall back to the operator's span (always present) if the operand
    // expression has no usable getSpan().
    const operand_span = bestExprSpan(section_expr, op.span);
    const lambda_span = operand_span.merge(op.span);

    const arg_var_p = try env.alloc.create(ast.Expr);
    arg_var_p.* = .{ .Var = .{ .name = arg_name, .span = op.span } };

    const fixed_p = try env.alloc.create(ast.Expr);
    fixed_p.* = section_expr;

    const left_p: *const ast.Expr = if (side == .left) fixed_p else arg_var_p;
    const right_p: *const ast.Expr = if (side == .left) arg_var_p else fixed_p;

    const body_p = try env.alloc.create(ast.Expr);
    body_p.* = .{ .InfixApp = .{ .left = left_p, .op = op, .right = right_p } };

    const pats = try env.alloc.alloc(ast.Pattern, 1);
    pats[0] = .{ .Var = .{ .name = arg_name, .span = lambda_span } };
    return ast.Expr{ .Lambda = .{ .patterns = pats, .body = body_p } };
}

// ── Tests ──────────────────────────────────────────────────────────────

const testing = std.testing;

fn testSpan() SourceSpan {
    return SourceSpan.init(SourcePos.init(1, 1, 1), SourcePos.init(1, 1, 10));
}

fn testQName(name: []const u8) ast.QName {
    return .{ .name = name, .span = testSpan() };
}

fn testPatternVar(name: []const u8) ast.Pattern {
    return .{ .Var = .{ .name = name, .span = testSpan() } };
}

fn makeModule(decls: []const ast.Decl) ast.Module {
    return .{
        .module_name = "Test",
        .exports = null,
        .imports = &.{},
        .declarations = decls,
        .span = testSpan(),
    };
}

// ── Scope tests ────────────────────────────────────────────────────────

test "Scope: lookup in single frame" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var scope = try Scope.init(alloc);
    defer scope.deinit();

    var supply = UniqueSupply{};
    const n = supply.freshName("x");
    try scope.bind("x", n);
    const found = scope.lookup("x");
    try testing.expect(found != null);
    try testing.expect(found.?.eql(n));
}

test "Scope: lookup misses absent name" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var scope = try Scope.init(alloc);
    defer scope.deinit();
    try testing.expect(scope.lookup("y") == null);
}

test "Scope: inner binding shadows outer" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var scope = try Scope.init(alloc);
    defer scope.deinit();
    var supply = UniqueSupply{};

    const outer = supply.freshName("x");
    try scope.bind("x", outer);
    try scope.push();
    const inner = supply.freshName("x");
    try scope.bind("x", inner);

    const found = scope.lookup("x").?;
    try testing.expect(found.eql(inner));
    try testing.expect(!found.eql(outer));
}

test "Scope: after pop, outer binding is restored" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var scope = try Scope.init(alloc);
    defer scope.deinit();
    var supply = UniqueSupply{};

    const outer = supply.freshName("x");
    try scope.bind("x", outer);
    try scope.push();
    try scope.bind("x", supply.freshName("x"));
    scope.pop();

    const found = scope.lookup("x").?;
    try testing.expect(found.eql(outer));
}

test "Scope: boundInCurrentFrame detects duplicates" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var scope = try Scope.init(alloc);
    defer scope.deinit();
    var supply = UniqueSupply{};

    try testing.expect(!scope.boundInCurrentFrame("f"));
    try scope.bind("f", supply.freshName("f"));
    try testing.expect(scope.boundInCurrentFrame("f"));
}

// ── rename: integration tests ──────────────────────────────────────────

test "rename: simple function binding gets a unique Name" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    // `main = putStrLn "hello"`
    const rhs_lit = ast.Expr{ .Lit = .{ .String = .{ .value = "hello", .span = testSpan() } } };
    const arg_expr = ast.Expr{ .Var = testQName("putStrLn") };
    const app = ast.Expr{ .App = .{ .fn_expr = &arg_expr, .arg_expr = &rhs_lit } };
    const decls = [_]ast.Decl{.{ .FunBind = .{
        .name = "main",
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = app }, .where_clause = null, .span = testSpan() }},
        .span = testSpan(),
    } }};
    const module = makeModule(&decls);
    const rm = try rename(module, &env);

    try testing.expect(!diags.hasErrors());
    try testing.expectEqual(@as(usize, 1), rm.declarations.len);
    try testing.expectEqualStrings("main", rm.declarations[0].FunBind.name.base);
}

test "rename: unbound variable emits diagnostic" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    // `f = notInScope`
    const rhs = ast.Expr{ .Var = testQName("notInScope") };
    const decls = [_]ast.Decl{.{ .FunBind = .{
        .name = "f",
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = rhs }, .where_clause = null, .span = testSpan() }},
        .span = testSpan(),
    } }};
    const module = makeModule(&decls);
    _ = try rename(module, &env);

    try testing.expect(diags.hasErrors());
    try testing.expectEqual(@as(usize, 1), diags.errorCount());
    try testing.expectEqual(DiagnosticCode.unbound_variable, diags.diagnostics.items[0].code);
}

test "rename: lambda parameters are in scope in body" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    // `f = \x -> x`
    const body = ast.Expr{ .Var = testQName("x") };
    const lam = ast.Expr{ .Lambda = .{ .patterns = &.{testPatternVar("x")}, .body = &body } };
    const decls = [_]ast.Decl{.{ .FunBind = .{
        .name = "f",
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lam }, .where_clause = null, .span = testSpan() }},
        .span = testSpan(),
    } }};
    const module = makeModule(&decls);
    _ = try rename(module, &env);

    // No unbound variable errors — `x` should be in scope.
    try testing.expect(!diags.hasErrors());
}

test "rename: lambda parameter does not leak out of body" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    // `f = \x -> x`
    // `g = x`  ← x not in scope here
    const body = ast.Expr{ .Var = testQName("x") };
    const lam = ast.Expr{ .Lambda = .{ .patterns = &.{testPatternVar("x")}, .body = &body } };
    const rhs_g = ast.Expr{ .Var = testQName("x") };
    const decls = [_]ast.Decl{
        .{ .FunBind = .{
            .name = "f",
            .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lam }, .where_clause = null, .span = testSpan() }},
            .span = testSpan(),
        } },
        .{ .FunBind = .{
            .name = "g",
            .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = rhs_g }, .where_clause = null, .span = testSpan() }},
            .span = testSpan(),
        } },
    };
    const module = makeModule(&decls);
    _ = try rename(module, &env);

    try testing.expect(diags.hasErrors());
    try testing.expectEqual(@as(usize, 1), diags.errorCount());
}

test "rename: duplicate top-level binding emits diagnostic" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    const lit = ast.Expr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const decl = ast.Decl{ .FunBind = .{
        .name = "f",
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lit }, .where_clause = null, .span = testSpan() }},
        .span = testSpan(),
    } };
    const decls = [_]ast.Decl{ decl, decl }; // same name twice
    const module = makeModule(&decls);
    _ = try rename(module, &env);

    try testing.expect(diags.hasErrors());
    try testing.expectEqual(DiagnosticCode.duplicate_definition, diags.diagnostics.items[0].code);
}

test "rename: function equation patterns introduce binders" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    // `f x = x`
    const body = ast.Expr{ .Var = testQName("x") };
    const decls = [_]ast.Decl{.{ .FunBind = .{
        .name = "f",
        .equations = &.{.{
            .patterns = &.{testPatternVar("x")},
            .rhs = .{ .UnGuarded = body },
            .where_clause = null,
            .span = testSpan(),
        }},
        .span = testSpan(),
    } }};
    const module = makeModule(&decls);
    _ = try rename(module, &env);
    try testing.expect(!diags.hasErrors());
}

test "rename: mutual recursion — both names visible" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    // `even n = odd n`
    // `odd n = even n`
    const rhs_even = ast.Expr{ .App = .{
        .fn_expr = &ast.Expr{ .Var = testQName("odd") },
        .arg_expr = &ast.Expr{ .Var = testQName("n") },
    } };
    const rhs_odd = ast.Expr{ .App = .{
        .fn_expr = &ast.Expr{ .Var = testQName("even") },
        .arg_expr = &ast.Expr{ .Var = testQName("n") },
    } };
    const decls = [_]ast.Decl{
        .{ .FunBind = .{
            .name = "even",
            .equations = &.{.{ .patterns = &.{testPatternVar("n")}, .rhs = .{ .UnGuarded = rhs_even }, .where_clause = null, .span = testSpan() }},
            .span = testSpan(),
        } },
        .{ .FunBind = .{
            .name = "odd",
            .equations = &.{.{ .patterns = &.{testPatternVar("n")}, .rhs = .{ .UnGuarded = rhs_odd }, .where_clause = null, .span = testSpan() }},
            .span = testSpan(),
        } },
    };
    const module = makeModule(&decls);
    _ = try rename(module, &env);
    try testing.expect(!diags.hasErrors());
}

test "rename: let-binding is in scope in body" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    // `f = let y = 1 in y`
    const lit = ast.Expr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const body_ref = ast.Expr{ .Var = testQName("y") };
    const let_expr = ast.Expr{ .Let = .{
        .binds = &.{.{ .FunBind = .{
            .name = "y",
            .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lit }, .where_clause = null, .span = testSpan() }},
            .span = testSpan(),
        } }},
        .body = &body_ref,
    } };
    const decls = [_]ast.Decl{.{ .FunBind = .{
        .name = "f",
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = let_expr }, .where_clause = null, .span = testSpan() }},
        .span = testSpan(),
    } }};
    const module = makeModule(&decls);
    _ = try rename(module, &env);
    try testing.expect(!diags.hasErrors());
}

test "rename: built-in putStrLn resolves without error" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    const rhs = ast.Expr{ .Var = testQName("putStrLn") };
    const decls = [_]ast.Decl{.{ .FunBind = .{
        .name = "main",
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = rhs }, .where_clause = null, .span = testSpan() }},
        .span = testSpan(),
    } }};
    const module = makeModule(&decls);
    _ = try rename(module, &env);
    try testing.expect(!diags.hasErrors());
}

test "rename: two distinct functions get distinct Names" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    const lit1 = ast.Expr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const lit2 = ast.Expr{ .Lit = .{ .Int = .{ .value = 2, .span = testSpan() } } };
    const decls = [_]ast.Decl{
        .{ .FunBind = .{
            .name = "a",
            .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lit1 }, .where_clause = null, .span = testSpan() }},
            .span = testSpan(),
        } },
        .{ .FunBind = .{
            .name = "b",
            .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lit2 }, .where_clause = null, .span = testSpan() }},
            .span = testSpan(),
        } },
    };
    const module = makeModule(&decls);
    const rm = try rename(module, &env);

    try testing.expect(!diags.hasErrors());
    const name_a = rm.declarations[0].FunBind.name;
    const name_b = rm.declarations[1].FunBind.name;
    try testing.expect(!name_a.eql(name_b));
}

test "rename: user-defined function may shadow a Prelude built-in" {
    // Regression test for issue #407: defining `head x = x` must not
    // emit a "duplicate definition" error even though `head` is pre-bound
    // as a Prelude built-in by populateBuiltins.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    // `head x = x`  (shadows the Prelude `head`)
    const body = ast.Expr{ .Var = testQName("x") };
    const decls = [_]ast.Decl{.{ .FunBind = .{
        .name = "head",
        .equations = &.{.{
            .patterns = &.{testPatternVar("x")},
            .rhs = .{ .UnGuarded = body },
            .where_clause = null,
            .span = testSpan(),
        }},
        .span = testSpan(),
    } }};
    const module = makeModule(&decls);
    const rm = try rename(module, &env);

    // Must not emit a "duplicate definition" error.
    try testing.expect(!diags.hasErrors());
    // The renamed `head` must have a fresh unique (not the Prelude's).
    const head_name = rm.declarations[0].FunBind.name;
    try testing.expectEqualStrings("head", head_name.base);
    try testing.expect(head_name.unique.value >= Known.reserved_range_end);
}

test "rename: user-defined function may shadow imported Prelude seq (#954)" {
    // Boot modules assign fresh uniques to their exported binders, so Prelude's
    // re-exported `seq` is NOT in the reserved range.  A local definition
    // still shadows it (Haskell 2010 §5.3) without a duplicate error.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    // Simulate `seedRenamerFromImports` for Prelude's `seq` re-export.
    const imported_seq = Name{ .base = "seq", .unique = .{ .value = 1254 } };
    try env.scope.bind("seq", imported_seq);
    try env.markImportedName(imported_seq);

    // `seq x = x`  (shadows the imported `seq`)
    const body = ast.Expr{ .Var = testQName("x") };
    const decls = [_]ast.Decl{.{ .FunBind = .{
        .name = "seq",
        .equations = &.{.{
            .patterns = &.{testPatternVar("x")},
            .rhs = .{ .UnGuarded = body },
            .where_clause = null,
            .span = testSpan(),
        }},
        .span = testSpan(),
    } }};
    const module = makeModule(&decls);
    const rm = try rename(module, &env);

    try testing.expect(!diags.hasErrors());
    const seq_name = rm.declarations[0].FunBind.name;
    try testing.expectEqualStrings("seq", seq_name.base);
    try testing.expect(seq_name.unique.value >= Known.reserved_range_end);
    try testing.expect(seq_name.unique.value != imported_seq.unique.value);
}

// ── Issue #316: Duplicate record field name validation ─────────────────

/// Build a minimal `ast.Type.Con` for use in field type annotations.
fn testTypeCon(name: []const u8) ast.Type {
    return ast.Type{ .Con = .{ .name = name, .span = testSpan() } };
}

test "rename #316: duplicate field name across constructors emits error" {
    // Haskell 2010 §4.2.1 forbids the same field name appearing in multiple
    // constructors of a single data type.
    //
    // data Person = Person { name :: String, age :: Int }
    //            | Address { name :: String, street :: String }
    //                        ^^^^^ duplicate — must be rejected
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    const string_ty = testTypeCon("String");
    const int_ty = testTypeCon("Int");

    // Constructor 1: Person { name :: String, age :: Int }
    const con1_fields = [_]ast.FieldDecl{
        .{ .Record = .{ .name = "name", .type = string_ty } },
        .{ .Record = .{ .name = "age", .type = int_ty } },
    };
    const con1 = ast.ConDecl{
        .name = "Person",
        .fields = &con1_fields,
        .span = testSpan(),
    };

    // Constructor 2: Address { name :: String, street :: String }
    // 'name' is duplicated from constructor 1.
    const con2_fields = [_]ast.FieldDecl{
        .{ .Record = .{ .name = "name", .type = string_ty } },
        .{ .Record = .{ .name = "street", .type = string_ty } },
    };
    const con2 = ast.ConDecl{
        .name = "Address",
        .fields = &con2_fields,
        .span = testSpan(),
    };

    const data_decl = ast.Decl{ .Data = .{
        .name = "Person",
        .tyvars = &.{},
        .constructors = &.{ con1, con2 },
        .deriving = &.{},
        .span = testSpan(),
    } };

    const module = makeModule(&.{data_decl});
    _ = try rename(module, &env);

    try testing.expect(diags.hasErrors());
    // Exactly one error: the duplicate 'name' field.
    try testing.expectEqual(@as(usize, 1), diags.diagnostics.items.len);
    try testing.expectEqual(DiagnosticCode.duplicate_definition, diags.diagnostics.items[0].code);
}

test "rename #316: unique field names across constructors does not error" {
    // A data type where all field names are distinct across constructors is valid.
    //
    // data Shape = Circle { radius :: Int }
    //            | Rect   { width :: Int, height :: Int }
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    const int_ty = testTypeCon("Int");

    const con1_fields = [_]ast.FieldDecl{
        .{ .Record = .{ .name = "radius", .type = int_ty } },
    };
    const con1 = ast.ConDecl{
        .name = "Circle",
        .fields = &con1_fields,
        .span = testSpan(),
    };

    const con2_fields = [_]ast.FieldDecl{
        .{ .Record = .{ .name = "width", .type = int_ty } },
        .{ .Record = .{ .name = "height", .type = int_ty } },
    };
    const con2 = ast.ConDecl{
        .name = "Rect",
        .fields = &con2_fields,
        .span = testSpan(),
    };

    const data_decl = ast.Decl{ .Data = .{
        .name = "Shape",
        .tyvars = &.{},
        .constructors = &.{ con1, con2 },
        .deriving = &.{},
        .span = testSpan(),
    } };

    const module = makeModule(&.{data_decl});
    _ = try rename(module, &env);

    try testing.expect(!diags.hasErrors());
}

test "rename #316: repeated field within the same constructor emits error" {
    // A single constructor may also not repeat a field name.
    //
    // data Bad = Bad { x :: Int, x :: Int }
    //                             ^ duplicate
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    const int_ty = testTypeCon("Int");

    const con_fields = [_]ast.FieldDecl{
        .{ .Record = .{ .name = "x", .type = int_ty } },
        .{ .Record = .{ .name = "x", .type = int_ty } },
    };
    const con = ast.ConDecl{
        .name = "Bad",
        .fields = &con_fields,
        .span = testSpan(),
    };

    const data_decl = ast.Decl{ .Data = .{
        .name = "Bad",
        .tyvars = &.{},
        .constructors = &.{con},
        .deriving = &.{},
        .span = testSpan(),
    } };

    const module = makeModule(&.{data_decl});
    _ = try rename(module, &env);

    try testing.expect(diags.hasErrors());
    try testing.expectEqual(DiagnosticCode.duplicate_definition, diags.diagnostics.items[0].code);
}

test "Scope.collectNames returns all bound names across frames" {
    var scope = try Scope.init(std.testing.allocator);
    defer scope.deinit();

    try scope.bind("foo", .{ .base = "foo", .unique = .{ .value = 1 } });
    try scope.bind("bar", .{ .base = "bar", .unique = .{ .value = 2 } });

    try scope.push();
    try scope.bind("baz", .{ .base = "baz", .unique = .{ .value = 3 } });

    var names: std.ArrayListUnmanaged([]const u8) = .empty;
    defer names.deinit(std.testing.allocator);
    try scope.collectNames(std.testing.allocator, &names);

    try testing.expect(names.items.len == 3);
}

// ── Tests for issue #660 ───────────────────────────────────────────────
//
// Regression guard: two class declarations where the first has a default
// method implementation must not corrupt the name resolution of the second
// class's methods.  See: https://github.com/adinapoli/rusholme/issues/660

test "rename #660: second class method resolves correctly after first class with default method" {
    // Regression test for issue #660:
    //
    //   class MyEq a where
    //     myEq  :: a -> a -> Bool
    //     myNeq :: a -> a -> Bool
    //     myNeq x y = myEq x y      -- default method
    //
    //   class MyShow a where
    //     myShow :: a -> String      -- this must NOT become "unbound"
    //
    // The default-method body `myNeq x y = myEq x y` calls renameMatch,
    // which pushes/pops a scope frame.  If that push/pop leaves the scope
    // in an inconsistent state, the second class's method name `myShow`
    // may fail to resolve in the typechecker (E002 "unbound variable").

    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    // Build the default-method body: `myEq x y`
    //
    //   App(App(Var("myEq"), Var("x")), Var("y"))
    const var_my_eq = ast.Expr{ .Var = testQName("myEq") };
    const var_x_body = ast.Expr{ .Var = testQName("x") };
    const var_y_body = ast.Expr{ .Var = testQName("y") };
    const app_inner = ast.Expr{ .App = .{ .fn_expr = &var_my_eq, .arg_expr = &var_x_body } };
    const app_outer = ast.Expr{ .App = .{ .fn_expr = &app_inner, .arg_expr = &var_y_body } };

    // Build the single-equation default: `myNeq x y = myEq x y`
    const pat_x = testPatternVar("x");
    const pat_y = testPatternVar("y");
    const default_match = ast.Match{
        .patterns = &.{ pat_x, pat_y },
        .rhs = .{ .UnGuarded = app_outer },
        .where_clause = null,
        .span = testSpan(),
    };

    // Build a simple Bool type for use in method signatures.
    const bool_ty = ast.Type{ .Con = .{ .name = "Bool", .span = testSpan() } };
    const string_ty = ast.Type{ .Con = .{ .name = "String", .span = testSpan() } };

    // Build the type `a -> a -> Bool` for myEq / myNeq.
    const tvar_a = ast.Type{ .Var = "a" };
    const arr_a_a_bool_inner: [3]*const ast.Type = .{ &tvar_a, &tvar_a, &bool_ty };
    const arr_a_a_bool = ast.Type{ .Fun = &arr_a_a_bool_inner };

    // Build the type `a -> String` for myShow.
    const arr_a_string: [2]*const ast.Type = .{ &tvar_a, &string_ty };
    const a_to_string = ast.Type{ .Fun = &arr_a_string };

    // class MyEq a where { myEq :: a -> a -> Bool; myNeq :: a -> a -> Bool; myNeq x y = myEq x y }
    const methods_eq = [_]ast.ClassMethod{
        .{
            .name = "myEq",
            .type = arr_a_a_bool,
            .default_implementation = null,
        },
        .{
            .name = "myNeq",
            .type = arr_a_a_bool,
            .default_implementation = &.{default_match},
        },
    };
    const class_eq = ast.Decl{ .Class = .{
        .context = null,
        .class_name = "MyEq",
        .tyvars = &.{"a"},
        .fundeps = &.{},
        .methods = &methods_eq,
        .span = testSpan(),
    } };

    // class MyShow a where { myShow :: a -> String }
    const methods_show = [_]ast.ClassMethod{
        .{
            .name = "myShow",
            .type = a_to_string,
            .default_implementation = null,
        },
    };
    const class_show = ast.Decl{ .Class = .{
        .context = null,
        .class_name = "MyShow",
        .tyvars = &.{"a"},
        .fundeps = &.{},
        .methods = &methods_show,
        .span = testSpan(),
    } };

    const module = makeModule(&.{ class_eq, class_show });
    const rm = try rename(module, &env);

    // No rename errors.
    try testing.expect(!diags.hasErrors());

    // The renamed module must have exactly two declarations.
    try testing.expectEqual(@as(usize, 2), rm.declarations.len);

    // The second declaration must be a ClassDecl for MyShow.
    const show_decl = rm.declarations[1].ClassDecl;
    try testing.expectEqualStrings("MyShow", show_decl.name.base);
    try testing.expectEqual(@as(usize, 1), show_decl.methods.len);

    // The myShow method must have been assigned a non-zero unique (i.e. it
    // was registered in Pass 1 and correctly looked up in Pass 2).
    const my_show_method = show_decl.methods[0];
    try testing.expectEqualStrings("myShow", my_show_method.name.base);
    try testing.expect(my_show_method.name.unique.value != 0);

    // The myNeq default method must also survive the round-trip intact.
    const eq_decl = rm.declarations[0].ClassDecl;
    try testing.expectEqualStrings("MyEq", eq_decl.name.base);
    const my_neq_method = eq_decl.methods[1];
    try testing.expectEqualStrings("myNeq", my_neq_method.name.base);
    try testing.expect(my_neq_method.default_impl != null);
    try testing.expectEqual(@as(usize, 1), my_neq_method.default_impl.?.len);
}

test "rename #309: list comprehension desugars via concat/map" {
    // `f xs = [x | x <- xs]`
    //
    // After desugaring per Haskell 2010 §3.11 we expect:
    //   concat (map (\$listcomp_v -> case $listcomp_v of x -> [x]) xs)
    //
    // We only verify that:
    //   (a) the rename pass produces no errors,
    //   (b) the body's outermost expression is `App` whose head resolves to
    //       `concat` — i.e. the desugaring was actually run.

    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    // Body: `[x | x <- xs]`
    const var_x = ast.Expr{ .Var = testQName("x") };
    const var_xs = ast.Expr{ .Var = testQName("xs") };
    const quals = [_]ast.Qualifier{
        .{ .Generator = .{ .pat = testPatternVar("x"), .expr = var_xs } },
    };
    const lc_body = ast.Expr{ .ListComp = .{
        .expr = &var_x,
        .qualifiers = &quals,
        .span = testSpan(),
    } };

    const decls = [_]ast.Decl{.{ .FunBind = .{
        .name = "f",
        .equations = &.{.{
            .patterns = &.{testPatternVar("xs")},
            .rhs = .{ .UnGuarded = lc_body },
            .where_clause = null,
            .span = testSpan(),
        }},
        .span = testSpan(),
    } }};
    const module = makeModule(&decls);
    const rm = try rename(module, &env);

    try testing.expect(!diags.hasErrors());

    // Inspect the renamed body: should be `App(App(Var(concat), _), _)` after
    // application of `concat` to `map ... xs` — i.e. the outermost node is App
    // and its head, following the App chain, resolves to a Var named "concat".
    const body = rm.declarations[0].FunBind.equations[0].rhs.UnGuarded;
    try testing.expect(body == .App);
    const head = headOfApp(&body);
    try testing.expect(head.* == .Var);
    try testing.expectEqualStrings("concat", head.Var.name.base);
}

fn headOfApp(e: *const RExpr) *const RExpr {
    var cur = e;
    while (cur.* == .App) cur = cur.App.fn_expr;
    return cur;
}

test "rename #736: sections desugar to Lambda+InfixApp" {
    // `f = (1 :)` uses the cons operator which is wired in by populateWiredIn.
    // The renamer should rewrite it into a Lambda whose body is an InfixApp.

    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    const one = ast.Expr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const op_qname = ast.QName{ .name = ":", .span = testSpan() };
    const left_sec = ast.Expr{ .LeftSection = .{ .expr = &one, .op = op_qname } };

    const decls = [_]ast.Decl{.{ .FunBind = .{
        .name = "f",
        .equations = &.{.{
            .patterns = &.{},
            .rhs = .{ .UnGuarded = left_sec },
            .where_clause = null,
            .span = testSpan(),
        }},
        .span = testSpan(),
    } }};
    const module = makeModule(&decls);
    const rm = try rename(module, &env);
    try testing.expect(!diags.hasErrors());

    const body = rm.declarations[0].FunBind.equations[0].rhs.UnGuarded;
    try testing.expect(body == .Lambda);
    try testing.expectEqual(@as(usize, 1), body.Lambda.params.len);
    try testing.expect(body.Lambda.body.* == .InfixApp);
    try testing.expectEqualStrings("(:)", body.Lambda.body.InfixApp.op.base);
}

test "rename #736: Negate desugars to App(negate, e)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, false);
    defer env.deinit();

    const five = ast.Expr{ .Lit = .{ .Int = .{ .value = 5, .span = testSpan() } } };
    const neg = ast.Expr{ .Negate = &five };

    const decls = [_]ast.Decl{.{ .FunBind = .{
        .name = "f",
        .equations = &.{.{
            .patterns = &.{},
            .rhs = .{ .UnGuarded = neg },
            .where_clause = null,
            .span = testSpan(),
        }},
        .span = testSpan(),
    } }};
    const module = makeModule(&decls);
    const rm = try rename(module, &env);
    try testing.expect(!diags.hasErrors());

    const body = rm.declarations[0].FunBind.equations[0].rhs.UnGuarded;
    try testing.expect(body == .App);
    try testing.expect(body.App.fn_expr.* == .Var);
    try testing.expectEqualStrings("negate", body.App.fn_expr.Var.name.base);
}

test "rename #904: literal stays monomorphic Int under NoImplicitPrelude without Num" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, true);
    defer env.deinit();

    // NoImplicitPrelude, no Num declared or imported → no rewrite.
    try testing.expect(!env.hasVisibleNumClass(&.{}));
    try testing.expect(!env.overload_int_literals);

    const lit = ast.Expr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const decls = [_]ast.Decl{.{ .FunBind = .{
        .name = "f",
        .equations = &.{.{
            .patterns = &.{},
            .rhs = .{ .UnGuarded = lit },
            .where_clause = null,
            .span = testSpan(),
        }},
        .span = testSpan(),
    } }};
    const module = makeModule(&decls);
    const rm = try rename(module, &env);
    try testing.expect(!diags.hasErrors());

    const body = rm.declarations[0].FunBind.equations[0].rhs.UnGuarded;
    try testing.expect(body == .Lit);
}

test "rename #904: literal rewrites to fromInteger under NoImplicitPrelude when Num is declared" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, true);
    defer env.deinit();

    // The module declares its own `Num` class (as GHC.Base does), so the
    // driver enables the rewrite even under NoImplicitPrelude.
    const num_decl = ast.Decl{ .Class = .{
        .context = null,
        .class_name = "Num",
        .tyvars = &.{"a"},
        .fundeps = &.{},
        .methods = &.{},
        .span = testSpan(),
    } };
    try testing.expect(env.hasVisibleNumClass(&.{num_decl}));
    env.enableOverloadedIntLiterals();

    const lit = ast.Expr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const decls = [_]ast.Decl{ num_decl, .{ .FunBind = .{
        .name = "f",
        .equations = &.{.{
            .patterns = &.{},
            .rhs = .{ .UnGuarded = lit },
            .where_clause = null,
            .span = testSpan(),
        }},
        .span = testSpan(),
    } } };
    const module = makeModule(&decls);
    const rm = try rename(module, &env);
    try testing.expect(!diags.hasErrors());

    const body = rm.declarations[1].FunBind.equations[0].rhs.UnGuarded;
    try testing.expect(body == .App);
    try testing.expect(body.App.fn_expr.* == .Var);
    try testing.expectEqualStrings("fromInteger", body.App.fn_expr.Var.name.base);
}

test "rename #904: imported Num class enables the literal rewrite" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, true);
    defer env.deinit();

    // Simulates the driver seeding class names from an imported module's
    // interface (seedRenamerFromIface).
    try env.visible_class_names.put(alloc, "Num", {});
    try testing.expect(env.hasVisibleNumClass(&.{}));
}

test "rename #823: type-only and term visibility union across imports" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var supply = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var env = try RenameEnv.init(alloc, &supply, &diags, true);
    defer env.deinit();

    // `import A (T)` binds T as type-only; resolving it as a term errors.
    const shared = Name{ .base = "T", .unique = .{ .value = 200 } };
    try env.bindImportedTypeName("T", shared);
    _ = try env.resolve("T", testSpan());
    try testing.expectEqual(@as(usize, 1), diags.errorCount());

    // A later `import A (T(..))` binds the shared type/constructor unique as
    // a term; it clears the type-only marking.
    try env.bindImportedConstructor("T", shared);
    const constructor_resolved = try env.resolve("T", testSpan());
    try testing.expect(constructor_resolved.eql(shared));
    try testing.expectEqual(@as(usize, 1), diags.errorCount());

    // Re-importing `T` as a type-only entity must not demote the unique
    // that is already term-visible.
    try env.bindImportedTypeName("T", shared);
    const after_type_reimport = try env.resolve("T", testSpan());
    try testing.expect(after_type_reimport.eql(shared));
    try testing.expectEqual(@as(usize, 1), diags.errorCount());

    // The same union holds in the reverse order for a distinct name.
    const other = Name{ .base = "U", .unique = .{ .value = 201 } };
    try env.bindImportedConstructor("U", other);
    try env.bindImportedTypeName("U", other);
    const other_resolved = try env.resolve("U", testSpan());
    try testing.expect(other_resolved.eql(other));
    try testing.expectEqual(@as(usize, 1), diags.errorCount());
}
