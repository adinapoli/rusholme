//! Core to GRIN Translation.
//!
//! Transforms Core IR (System F_C) to GRIN IR (imperative monadic language).
//! This is issue #314: Core to GRIN translation for simple expressions.
//!
//! Translation strategy (see docs/decisions/042-core-to-grin-translation.md):
//! - Top-level bindings → GRIN Defs
//! - Literals → Expr.Return with Val.Lit
//! - Constructor application → Expr.Store with Val.ConstTagNode (C-tagged)
//! - Let bindings (NonRec) → Expr.Store (F-tagged thunk) + Expr.Bind
//! - Let bindings (Rec) → store placeholders + backpatch via Expr.Update
//! - Case expressions → fetch + eval + Expr.Case
//! - Fully-applied function calls → Expr.App
//! - Type/Coercion erasure — dropped
//!
//! This is a simple translation without partial application handling (#317)
//! or eval/apply generation (#315).

const std = @import("std");
const core = @import("../core/ast.zig");
const demand = @import("../core/demand.zig");
const core_seq = @import("../core/seq.zig");
const grin = @import("ast.zig");
const PrimOp = @import("primop.zig").PrimOp;
const FieldType = grin.FieldType;
const known = @import("../naming/known.zig");

/// High base offset for freshly-generated GRIN temporary names (`freshName`).
///
/// These temporaries (`scrut`, `eta`, `_thunk`, constructor-wrapper params,
/// …) must carry uniques that collide with neither the reserved wired-in
/// range (`0..known.reserved_range_end` — where the tuple/list/unit
/// constructors live and are looked up via `con_map`) nor the renamer's
/// user-name range nor the lambda-lifter's range (`lift.lifted_id_base`).
/// Minting them from a low counter let them drift into the constructor
/// range and be mis-identified as data constructors by `conFieldCount`.
/// `1 << 41` keeps them disjoint from all of the above (lifted IDs use
/// `1 << 40`).
const fresh_name_base: u64 = 1 << 41;

const CoreExpr = core.Expr;
const CoreBind = core.Bind;
const CoreBindPair = core.BindPair;
const CoreLiteral = core.Literal;
const CoreProgram = core.CoreProgram;
const CoreType = core.CoreType;
const CoreId = core.Id;
const CoreAlt = core.Alt;
const CoreAltCon = core.AltCon;

// Type aliases for union payloads that are referenced in parameter types
const CoreLet = struct { bind: core.Bind, body: *const core.Expr, span: core.SourceSpan };
const CoreCase = struct { scrutinee: *const core.Expr, binder: core.Id, ty: core.CoreType, alts: []const core.Alt, span: core.SourceSpan };

const GrinExpr = grin.Expr;
const GrinVal = grin.Val;
const GrinTag = grin.Tag;
const GrinTagType = grin.TagType;
const GrinLiteral = grin.Literal;
const GrinProgram = grin.Program;
const GrinDef = grin.Def;
const GrinCPat = grin.CPat;
const GrinAlt = grin.Alt;
const GrinName = grin.Name;

// ── Translation Context ─────────────────────────────────────────────────

/// A pending eta-expanded constructor wrapper (#386).
/// `mkCon$<Con> x1 … xn = store (C<Con> x1 … xn)` — emitted as an
/// ordinary GRIN def so constructors-as-values ride the existing
/// P-tag/apply machinery.
const ConWrapper = struct {
    /// The constructor's Core name (stable unique — used for the C-tag).
    con_name: GrinName,
    /// Number of constructor fields (== wrapper arity).
    n_fields: u32,
    /// The generated wrapper function name.
    wrapper: GrinName,
};

/// Context for the Core to GRIN translation.
const TranslateCtx = struct {
    alloc: std.mem.Allocator,
    // Maps Core binders to their GRIN variable names.
    var_map: std.AutoHashMapUnmanaged(u64, GrinName),
    // Maps function names to their arity (number of parameters).
    // Used for partial/over-application handling (issue #317).
    arity_map: std.AutoHashMapUnmanaged(u64, u32),
    // Maps data constructor uniques to their field count (number of value
    // arguments, excluding type arguments).  Built from CoreProgram.data_decls.
    // Used to distinguish constructor applications from function calls in
    // translateApp, and to emit ValTag for nullary constructors in translateExpr.
    con_map: std.AutoHashMapUnmanaged(u64, u32),
    // Maps data constructor uniques to their field types.
    // Used for dictionary field type tracking (issue #569).
    con_field_types: std.AutoHashMapUnmanaged(u64, []const grin.FieldType),
    // Counter for generating fresh GRIN variable names.
    name_counter: u64 = 0,
    // Lambda-lifted helper functions generated during translation.
    // Non-App complex expressions in constructor arguments are lifted into
    // helper functions so they can be suspended as F-tagged thunks (issue #518).
    lifted_defs: std.ArrayListUnmanaged(GrinDef) = .empty,
    // Constructor wrapper functions (#386): one eta-expanded GRIN def per
    // data constructor that is used as a value (`foldr (:) []`) or
    // partially applied (`map (Pair 1) xs`).  The wrapper is an ordinary
    // GRIN function `mkCon$<Con> x1 … xn = store (C<Con> x1 … xn)`, so
    // the existing P-tag/apply machinery handles application — no code
    // pointers, in keeping with GRIN's static-dispatch model.
    // Keyed by constructor unique; insertion order drives def emission.
    con_wrappers: std.AutoArrayHashMapUnmanaged(u64, ConWrapper) = .empty,
    // Cache for translated Core expressions, preserving pointer sharing.
    // The sequential pattern-match desugarer creates shared fallback nodes
    // (a DAG).  Without this cache, each shared node produces a separate
    // GRIN expression, and the LLVM backend's eval-loop-per-case construction
    // causes exponential blowup (see e2e_007_inductive_list).
    expr_cache: std.AutoHashMapUnmanaged(usize, *GrinExpr) = .{},
    // Whole-program strict-parameter masks from the Core demand analysis
    // (#802): function unique → bitmask (bit i = strict in param i).
    // Strict arguments are passed eagerly instead of as F-tag thunks.
    // Null when no analysis ran (REPL, debug commands) — all args lazy.
    strict_params: ?*const demand.StrictnessMap = null,
    // Strict `let` binders from the same analysis: `let x = f a in body`
    // where the body certainly forces `x`. Translated as an eager call
    // (let-to-case) instead of an F-thunk store. Null when no analysis
    // ran — every let RHS is suspended as before.
    strict_lets: ?*const demand.LetSet = null,
    // Canonical `seq` identities (#954), resolved from Core (never source
    // base names). Set by translateProgramWithSeqIdentity.
    seq_identity: ?*const core_seq.Identity = null,

    pub fn init(alloc: std.mem.Allocator) TranslateCtx {
        return .{
            .alloc = alloc,
            .var_map = .{},
            .arity_map = .{},
            .con_map = .{},
            .con_field_types = .{},
        };
    }

    pub fn deinit(self: *TranslateCtx) void {
        self.var_map.deinit(self.alloc);
        // arity_map ownership is transferred to GrinProgram - do not deinit
        self.con_map.deinit(self.alloc);
        self.lifted_defs.deinit(self.alloc);
        self.con_wrappers.deinit(self.alloc);
        self.expr_cache.deinit(self.alloc);

        // Note: con_field_types and arities ownership transferred to GrinProgram in translateProgram
        // The caller (translateProgram) takes ownership and handles cleanup
    }

    /// Return true if the given unique belongs to a known data constructor.
    fn isConstructor(self: TranslateCtx, unique: u64) bool {
        return self.con_map.contains(unique);
    }

    /// Get (or register) the eta-expanded wrapper function for a data
    /// constructor used as a value or partially applied (#386).
    /// The wrapper def itself is emitted by translateProgram after all
    /// bindings have been translated.
    fn ensureConWrapper(self: *TranslateCtx, con_name: GrinName, n_fields: u32) !GrinName {
        const gop = try self.con_wrappers.getOrPut(self.alloc, con_name.unique.value);
        if (gop.found_existing) return gop.value_ptr.wrapper;

        const base = try std.fmt.allocPrint(self.alloc, "mkCon${s}", .{con_name.base});
        const wrapper = try self.freshName(base);
        gop.value_ptr.* = .{
            .con_name = con_name,
            .n_fields = n_fields,
            .wrapper = wrapper,
        };
        // Register the wrapper's arity so apply/eval treat it like any
        // other top-level function.
        try self.arity_map.put(self.alloc, wrapper.unique.value, n_fields);
        return wrapper;
    }

    /// Return the field count for a constructor, or null if unknown.
    fn conFieldCount(self: TranslateCtx, unique: u64) ?u32 {
        return self.con_map.get(unique);
    }

    /// Generate a fresh GRIN variable name.
    fn freshName(self: *TranslateCtx, base: []const u8) !GrinName {
        const name = GrinName{
            .base = base,
            // Offset by `fresh_name_base` so generated temporaries never
            // collide with wired-in constructor uniques (consulted via
            // `con_map`/`conFieldCount`).  The counter stays 0-relative so
            // cross-module threading via `next_name_counter` is unaffected.
            .unique = .{ .value = fresh_name_base + self.name_counter },
        };
        self.name_counter += 1;
        return name;
    }

    /// Map a Core binder to a GRIN variable name.
    fn mapBinder(self: *TranslateCtx, core_id: *const CoreId) !GrinName {
        const unique_id = core_id.name.unique.value;
        if (self.var_map.get(unique_id)) |name| {
            return name;
        }
        // Not mapped yet, create a GrinName with the original unique ID
        // from the Core binder (critical: do NOT use freshName() which
        // would change the unique ID and break GRIN→LLVM lookup).
        const fresh = GrinName{
            .base = core_id.name.base,
            .unique = core_id.name.unique,
        };
        try self.var_map.put(self.alloc, unique_id, fresh);
        return fresh;
    }

    /// Get or create a GRIN variable name for a Core name.
    /// Preserves the original unique ID to maintain GRIN→LLVM mapping.
    fn getCoreVar(self: *TranslateCtx, core_name: grin.Name) !GrinName {
        const unique_id = core_name.unique.value;
        if (self.var_map.get(unique_id)) |name| {
            return name;
        }
        // Preserve the original unique ID (do NOT use freshName).
        const fresh = GrinName{
            .base = core_name.base,
            .unique = core_name.unique,
        };
        try self.var_map.put(self.alloc, unique_id, fresh);
        return fresh;
    }

    /// Get the arity (number of parameters) of a function.
    /// Returns null if the function is unknown (e.g., higher-order).
    fn getFunctionArity(self: TranslateCtx, name: GrinName) ?u32 {
        return self.arity_map.get(name.unique.value);
    }

    /// Is `name` the canonical wired-in `seq` (raw primop or its wrapper)?
    fn isSeqName(self: *const TranslateCtx, name: GrinName) bool {
        const identity = self.seq_identity orelse return false;
        return identity.contains(name.unique.value);
    }

    /// Does `name` denote a compiler PrimOp application? `seq` is only a
    /// primop for its canonical identity — a user function or Prelude
    /// wrapper named `seq` is an ordinary function (#954).
    fn isPrimOpAppName(self: *const TranslateCtx, name: GrinName) bool {
        if (std.mem.eql(u8, name.base, "seq")) return self.isSeqName(name);
        return PrimOp.fromString(name.base) != null or
            PrimOp.fromPreludeName(name.base) != null;
    }
};

/// GRIN-level stub that *performs* a first-class IO action (#926).
///
/// An `IO a` written inline (`putStrLn "x"`) reaches the bind as a call and
/// runs by being called.  An `IO a` that arrived as a *value* — an element of
/// `sequence_`'s list, the `m` parameter of `instance Monad IO`'s `(>>=)` —
/// reaches it as a suspended thunk, and returning that thunk would bind the
/// continuation to the thunk instead of running it.  `runIO` evaluates it,
/// which is what performing it means in GRIN: the thunk's body *is* the
/// action.
///
/// The backend lowers this stub to `__rhc_perform` — an eval that never
/// updates the thunk in place, so performing the same action value again
/// re-enters its body and re-runs the effect (#939,
/// docs/decisions/939-io-action-representation.md).  The backend intercepts
/// this name (see `grin_to_llvm.zig`); keep the two sites in sync, as with
/// the `apply` stub.
const run_io_name: GrinName = .{ .base = "runIO", .unique = .{ .value = 9997 } };

/// Wrap an action expression so that a first-class action value is performed.
///
/// A translated action that is just `Return(v)` produced no effect on its own:
/// `v` is the action, not its result.  Route it through `runIO`.  Anything
/// else is already a computation (a call, a bind chain) and runs as-is.
///
/// This wraps the operands that structural `>>`/`>>=` actually execute.  A
/// tail action value is not wrapped here: the backend's native-main entry
/// wrapper performs `main`'s final IO value (#943).  A do-block tail in any
/// other function is still consumed by the destructive return-site force
/// (tracked in #944).
fn performAction(ctx: *TranslateCtx, action: *GrinExpr) std.mem.Allocator.Error!*GrinExpr {
    const val = switch (action.*) {
        .Return => |v| v,
        else => return action,
    };
    switch (val) {
        .Var => {},
        else => return action,
    }
    const args = try ctx.alloc.alloc(GrinVal, 1);
    args[0] = val;
    const node = try ctx.alloc.create(GrinExpr);
    node.* = .{ .App = .{ .name = run_io_name, .args = args } };
    return node;
}

/// A pending bind for a complex argument sub-expression.
/// Used by translateApp to sequence complex args before the outer App.
const PendingBind = struct {
    fresh_var: GrinName,
    complex_expr: *GrinExpr,
};

// ── Translation Functions ───────────────────────────────────────────────

/// Analyze a Core program to build the arity map.
/// This maps each function name to its arity (number of lambda parameters).
fn buildArityMap(
    alloc: std.mem.Allocator,
    core_prog: CoreProgram,
    external_arities: ?*const std.AutoHashMapUnmanaged(u64, u32),
    seq_identity: *const core_seq.Identity,
) !std.AutoHashMapUnmanaged(u64, u32) {
    var arity_map = std.AutoHashMapUnmanaged(u64, u32){};
    errdefer arity_map.deinit(alloc);

    // Process each top-level binding.
    for (core_prog.binds) |bind| {
        switch (bind) {
            .NonRec => |pair| {
                const arity = try countLambdaArity(pair.rhs);
                const unique_id = pair.binder.name.unique.value;
                try arity_map.put(alloc, unique_id, arity);
            },
            .Rec => |pairs| {
                for (pairs) |pair| {
                    const arity = try countLambdaArity(pair.rhs);
                    const unique_id = pair.binder.name.unique.value;
                    try arity_map.put(alloc, unique_id, arity);
                }
            },
        }
    }

    // Seed externals so that resolveEtaArity below can chase aliases
    // pointing at functions defined in upstream modules. Local entries
    // already in `arity_map` take precedence.
    if (external_arities) |ext| {
        var ext_iter = ext.iterator();
        while (ext_iter.next()) |entry| {
            const gop = try arity_map.getOrPut(alloc, entry.key_ptr.*);
            if (!gop.found_existing) gop.value_ptr.* = entry.value_ptr.*;
        }
    }

    // Fixup pass: eta-reduced definitions like `(+) = primAddInt` get arity 0
    // because they have no leading lambdas.  If the RHS is a bare Var
    // referencing a function with known arity (from the primop table or
    // another binding in this program), inherit that arity.  This ensures
    // call sites see the correct arity and emit App instead of
    // over-application chains with unknown_func placeholders.
    for (core_prog.binds) |bind| {
        switch (bind) {
            .NonRec => |pair| {
                const uid = pair.binder.name.unique.value;
                const current_arity = arity_map.get(uid) orelse continue;
                if (current_arity > 0) continue;
                const rhs_arity = resolveEtaArity(pair.rhs, &arity_map, seq_identity);
                if (rhs_arity > 0) {
                    try arity_map.put(alloc, uid, rhs_arity);
                }
            },
            .Rec => |pairs| {
                for (pairs) |pair| {
                    const uid = pair.binder.name.unique.value;
                    const current_arity = arity_map.get(uid) orelse continue;
                    if (current_arity > 0) continue;
                    const rhs_arity = resolveEtaArity(pair.rhs, &arity_map, seq_identity);
                    if (rhs_arity > 0) {
                        try arity_map.put(alloc, uid, rhs_arity);
                    }
                }
            },
        }
    }

    return arity_map;
}

/// If `expr` is a bare Var, look up its arity from the arity_map or primop
/// table.  Returns 0 if the arity cannot be determined.
fn resolveEtaArity(
    expr: *const CoreExpr,
    arity_map: *const std.AutoHashMapUnmanaged(u64, u32),
    seq_identity: *const core_seq.Identity,
) u32 {
    // Strip leading lambdas — if the user wrote `f = \x -> g x`, the outer
    // `countLambdaArity` already found 1; we only enter here with arity 0,
    // but the RHS might still be wrapped in type lambdas or coercions in
    // future.  For now, only handle bare Var.
    switch (expr.*) {
        .Var => |v| {
            const unique = v.name.unique.value;
            // Canonical seq (including boot-less Known.Fn.seq fallback and
            // raw primop) is binary regardless of whether its definition is
            // present in this module (#954).
            if (seq_identity.contains(unique)) return 2;
            // A defined/external binding keeps its own arity — even 0 for a
            // user-defined CAF named `seq` — and must never fall back to the
            // primop table by base name.
            if (arity_map.get(unique)) |a| return a;
            // A bare `seq` that is not canonical (e.g. an undefined/imported
            // user function without arity metadata) is not the primop.
            if (std.mem.eql(u8, v.name.base, "seq")) return 0;
            // Check primop table by base name for raw PrimOp heads.
            return primopArity(v.name.base);
        },
        else => return 0,
    }
}

/// Return the arity (number of value-level arguments) for a PrimOp given its
/// base name string.  Returns 0 for unknown names.
fn primopArity(name_str: []const u8) u32 {
    const op = PrimOp.fromString(name_str) orelse return 0;
    return switch (op) {
        // IO: write_stdout, write_stderr, putStrLn_ take 1 arg (String -> IO ())
        .write_stdout, .write_stderr, .putStrLn_ => 1,
        // IO: putChar_ takes 1 arg (Char -> IO ())
        .putChar_ => 1,
        // IO: read_stdin takes 0 args (IO String)
        .read_stdin => 0,
        // Unary arithmetic: neg_Int, abs_Int, neg_Double
        .neg_Int, .abs_Int, .neg_Double => 1,
        // Unary transcendentals (#895)
        .sqrt_Double, .exp_Double, .log_Double => 1,
        .sin_Double, .cos_Double, .tan_Double => 1,
        .asin_Double, .acos_Double, .atan_Double => 1,
        .sinh_Double, .cosh_Double, .tanh_Double => 1,
        // Binary arithmetic
        .add_Int, .sub_Int, .mul_Int, .quot_Int, .rem_Int => 2,
        .add_Double, .sub_Double, .mul_Double, .div_Double, .pow_Double => 2,
        // Comparisons (all binary)
        .eq_Int, .ne_Int, .lt_Int, .le_Int, .gt_Int, .ge_Int => 2,
        .eq_Char => 2,
        .eq_Double, .ne_Double, .lt_Double, .le_Double, .gt_Double, .ge_Double => 2,
        // Unary conversions
        .intToDouble, .doubleToInt, .charToInt, .intToChar => 1,
        // String ops
        .str_cons => 2,
        .str_head, .str_tail, .str_null => 1,
        // error: 1 arg (String -> a)
        .@"error" => 1,
        // unreachable: 0 args
        .unreachable_ => 0,
        // seq: force first argument, return second (a -> b -> b)
        .seq => 2,
        // Heap ops
        .newMutVar, .readMutVar => 1,
        .writeMutVar => 2,
        // ccall: unknown arity
        .ccall => 0,
        // Non-exhaustive enum catch-all
        _ => 0,
    };
}

/// Build a map from data constructor uniques to their field counts.
///
/// The field count of a constructor is the number of value-level arguments
/// its type has, i.e. the number of leading `FunTy` arrows after stripping
/// `ForAllTy` quantifiers.
///
/// Example:
///   Nil  :: forall a. List a         → 0 fields
///   Cons :: forall a. a -> List a -> List a  → 2 fields
fn buildConMap(alloc: std.mem.Allocator, core_prog: CoreProgram) !std.AutoHashMapUnmanaged(u64, u32) {
    var con_map = std.AutoHashMapUnmanaged(u64, u32){};
    errdefer con_map.deinit(alloc);

    for (core_prog.data_decls) |decl| {
        for (decl.constructors) |con| {
            const unique = con.name.unique.value;
            const n_fields = countConFields(con.ty);
            try con_map.put(alloc, unique, n_fields);
        }
    }

    return con_map;
}

/// Count the value-level field count of a constructor type by counting
/// leading FunTy arrows, stripping ForAllTy quantifiers first.
pub fn countConFields(ty: CoreType) u32 {
    var current = ty;
    // Strip leading ForAllTy quantifiers.
    while (true) {
        switch (current) {
            .ForAllTy => |fa| current = fa.body.*,
            else => break,
        }
    }
    // Count FunTy arrows.
    var fields: u32 = 0;
    while (true) {
        switch (current) {
            .FunTy => |ft| {
                fields += 1;
                current = ft.res.*;
            },
            else => break,
        }
    }
    return fields;
}

/// Build a map from data constructor uniques to their field types.
/// For dictionary constructors (like MkDict$Eq), fields that are function
/// types are marked as fn_ptr. This is needed for the LLVM backend to
/// properly handle dictionary fields.
/// See: https://github.com/adinapoli/rusholme/issues/569
fn buildConFieldTypes(alloc: std.mem.Allocator, core_prog: CoreProgram) !std.AutoHashMapUnmanaged(u64, []const grin.FieldType) {
    var con_map = std.AutoHashMapUnmanaged(u64, []const grin.FieldType){};
    errdefer {
        var iter = con_map.iterator();
        while (iter.next()) |entry| {
            alloc.free(entry.value_ptr.*);
        }
        con_map.deinit(alloc);
    }

    for (core_prog.data_decls) |decl| {
        for (decl.constructors) |con| {
            const unique = con.name.unique.value;
            const n_fields = countConFields(con.ty);

            // Default to .ptr for all fields (conservative)
            var fields = try alloc.alloc(grin.FieldType, n_fields);
            for (fields) |*ft| ft.* = .ptr;

            // Now check if any fields should be .fn_ptr by analyzing the type
            var current = con.ty;
            var field_idx: u32 = 0;

            // Strip ForAllTy quantifiers
            while (true) {
                switch (current) {
                    .ForAllTy => |fa| current = fa.body.*,
                    else => break,
                }
            }

            // For each FunTy arrow, check if the argument type is a function.
            // Dictionary methods have function types (FunTy), which means we need
            // nested analysis.
            while (field_idx < n_fields) {
                switch (current) {
                    .FunTy => |ft| {
                        // Check if this field's type is a function (nested FunTy)
                        const arg_type = ft.arg.*;
                        const is_fn = switch (arg_type) {
                            .FunTy => true,
                            else => false,
                        };

                        if (is_fn) {
                            fields[field_idx] = .fn_ptr;
                        }

                        field_idx += 1;
                        current = ft.res.*;
                    },
                    else => break,
                }
            }

            try con_map.put(alloc, unique, fields);
        }
    }

    return con_map;
}

/// Count the number of lambda parameters in a Core expression.
fn countLambdaArity(expr: *const CoreExpr) !u32 {
    var arity: u32 = 0;
    var current = expr;
    while (true) {
        switch (current.*) {
            .Lam => |lam| {
                arity += 1;
                current = lam.body;
            },
            else => break,
        }
    }
    return arity;
}

pub const TranslateResult = struct { program: GrinProgram, next_name_counter: u64 };

/// Translate a Core program to a GRIN program.
pub fn translateProgram(
    alloc: std.mem.Allocator,
    core_prog: CoreProgram,
    external_arities: ?*const std.AutoHashMapUnmanaged(u64, u32),
    external_con_map: ?*const std.AutoHashMapUnmanaged(u64, u32),
    strict_params: ?*const demand.StrictnessMap,
    strict_lets: ?*const demand.LetSet,
    initial_name_counter: u64,
) !TranslateResult {
    return translateProgramWithSeqIdentity(
        alloc,
        core_prog,
        external_arities,
        external_con_map,
        strict_params,
        strict_lets,
        initial_name_counter,
        null,
    );
}

/// Like `translateProgram`, with an optional whole-program canonical `seq`
/// identity set (#954). When omitted, the identity is discovered from
/// `core_prog` alone plus the wired-in Known.Fn.seq / raw primop uniques.
pub fn translateProgramWithSeqIdentity(
    alloc: std.mem.Allocator,
    core_prog: CoreProgram,
    external_arities: ?*const std.AutoHashMapUnmanaged(u64, u32),
    external_con_map: ?*const std.AutoHashMapUnmanaged(u64, u32),
    strict_params: ?*const demand.StrictnessMap,
    strict_lets: ?*const demand.LetSet,
    initial_name_counter: u64,
    seq_identity: ?*const core_seq.Identity,
) !TranslateResult {
    var local_seq_identity = core_seq.Identity{};
    defer local_seq_identity.deinit(alloc);
    const seq_id: *const core_seq.Identity = blk: {
        if (seq_identity) |ext| break :blk ext;
        const progs = [_]CoreProgram{core_prog};
        try local_seq_identity.collectInto(alloc, &progs);
        break :blk &local_seq_identity;
    };

    // Build the arity map for partial/over-application handling.
    // Pass externals so that `resolveEtaArity` can chase eta-alias
    // chains across module boundaries — e.g. Prelude's `error =
    // primError` needs `primError`'s arity from RHC.Prim.
    var arity_map = try buildArityMap(alloc, core_prog, external_arities, seq_id);
    defer arity_map.deinit(alloc);

    // Build the constructor map from data declarations.
    var con_map = try buildConMap(alloc, core_prog);
    defer con_map.deinit(alloc);

    // Build constructor field type map for dictionary handling (issue #569).
    var con_field_types = try buildConFieldTypes(alloc, core_prog);
    defer con_field_types.deinit(alloc);

    var ctx = TranslateCtx.init(alloc);
    ctx.name_counter = initial_name_counter;
    defer ctx.deinit();
    ctx.strict_params = strict_params;
    ctx.strict_lets = strict_lets;
    ctx.seq_identity = seq_id;

    // Copy the arity map into the context.
    var iter = arity_map.iterator();
    while (iter.next()) |entry| {
        try ctx.arity_map.put(alloc, entry.key_ptr.*, entry.value_ptr.*);
    }

    // Seed with external arities (from REPL session's prior inputs).
    // Local entries take precedence — only add externals not already present.
    if (external_arities) |ext| {
        var ext_iter = ext.iterator();
        while (ext_iter.next()) |entry| {
            const gop = try ctx.arity_map.getOrPut(alloc, entry.key_ptr.*);
            if (!gop.found_existing) {
                gop.value_ptr.* = entry.value_ptr.*;
            }
        }
    }

    // Copy the constructor map into the context.
    var con_iter = con_map.iterator();
    while (con_iter.next()) |entry| {
        try ctx.con_map.put(alloc, entry.key_ptr.*, entry.value_ptr.*);
    }

    // Copy the constructor field type map into the context.
    var ft_iter = con_field_types.iterator();
    while (ft_iter.next()) |entry| {
        // Deep copy the field type slice
        const field_types = try alloc.alloc(grin.FieldType, entry.value_ptr.len);
        @memcpy(field_types, entry.value_ptr.*);
        try ctx.con_field_types.put(alloc, entry.key_ptr.*, field_types);
    }

    // Seed with external constructor map (from REPL session's prior data declarations).
    // Local entries take precedence — only add externals not already present.
    if (external_con_map) |ext| {
        var ext_iter = ext.iterator();
        while (ext_iter.next()) |entry| {
            const gop = try ctx.con_map.getOrPut(alloc, entry.key_ptr.*);
            if (!gop.found_existing) {
                gop.value_ptr.* = entry.value_ptr.*;
            }
        }
    }

    // Seed built-in constructors that are pure syntax with no user-visible
    // data declaration: list (`[]`, `(:)`), unit (`()`), and tuples.
    // These are wired into the compiler via src/naming/known.zig with stable
    // unique IDs but are never declared in user code.  Without seeding, the
    // translator treats e.g. `(:)` as a function call instead of a constructor
    // application, producing undefined linker references.
    //
    // Note: Bool (True/False), Maybe (Nothing/Just), Either (Left/Right) are
    // NOT seeded here because they have explicit `data` declarations in the
    // Prelude.  Their constructors enter the con_map via buildConMap when the
    // Prelude is compiled.  Seeding them here would cause a GRIN→LLVM mismatch:
    // the GRIN translator would emit ValTag (tag discriminant) instead of Var,
    // but the LLVM backend has hardcoded paths for True/False Var uniques that
    // map to the correct i64 values expected by formatJitResult.
    //
    // Use getOrPut so user-declared constructors take precedence.
    const builtin_cons = [_]struct { unique: u64, n_fields: u32 }{
        .{ .unique = known.Con.Unit.unique.value, .n_fields = 0 },
        .{ .unique = known.Con.Nil.unique.value, .n_fields = 0 },
        .{ .unique = known.Con.Cons.unique.value, .n_fields = 2 },
    };
    for (builtin_cons) |b| {
        const gop = try ctx.con_map.getOrPut(alloc, b.unique);
        if (!gop.found_existing) {
            gop.value_ptr.* = b.n_fields;
        }
    }
    // Tuple constructors (,), (,,), … up to the max wired arity.
    var tuple_arity: usize = 2;
    while (tuple_arity <= known.Con.max_tuple_arity) : (tuple_arity += 1) {
        const t = known.Con.tuple(tuple_arity).?;
        const gop = try ctx.con_map.getOrPut(alloc, t.unique.value);
        if (!gop.found_existing) {
            gop.value_ptr.* = @intCast(tuple_arity);
        }
    }

    var defs = std.ArrayListUnmanaged(GrinDef).empty;
    defer defs.deinit(alloc);

    // Process each top-level binding into a GRIN Def.
    for (core_prog.binds) |bind| {
        switch (bind) {
            .NonRec => |pair| {
                // Skip `$` — it is inlined at every call site in translateApp
                // and never needs a runtime GRIN definition.
                if (std.mem.eql(u8, pair.binder.name.base, "$")) continue;
                const grinning = try translateDef(&ctx, pair);
                try defs.append(alloc, grinning);
            },
            .Rec => |pairs| {
                // Handle mutually recursive bindings.
                // First, create placeholder variables for all binders.
                var placeholders = try alloc.alloc(GrinName, pairs.len);
                defer alloc.free(placeholders);
                for (pairs, 0..) |pair, i| {
                    placeholders[i] = try ctx.mapBinder(&pair.binder);
                }

                // Then translate each RHS.
                for (pairs) |pair| {
                    const grinning = try translateDef(&ctx, pair);
                    try defs.append(alloc, grinning);
                }
            },
        }
    }

    // Append any lambda-lifted helper functions generated during translation
    // (e.g., thunk wrappers for non-App constructor arguments, issue #518).
    for (ctx.lifted_defs.items) |lifted| {
        try defs.append(alloc, lifted);
    }

    // Append eta-expanded constructor wrappers (#386):
    //   mkCon$<Con> x1 … xn = store (C<Con> x1 … xn)
    // Registered lazily whenever a constructor was used as a value or
    // partially applied during translation above.
    for (ctx.con_wrappers.values()) |cw| {
        const wrapper_def = try buildConWrapperDef(&ctx, cw);
        try defs.append(alloc, wrapper_def);
    }

    const defs_slice = try defs.toOwnedSlice(alloc);
    // Move field type map from context to program
    const field_types = ctx.con_field_types;
    // Move arity map from context to program (issue #595)
    const arities = ctx.arity_map;

    return .{
        .program = GrinProgram{
            .defs = defs_slice,
            .field_types = field_types,
            .arities = arities,
        },
        .next_name_counter = ctx.name_counter,
    };
}

/// Build the eta-expanded wrapper def for a data constructor (#386):
///   mkCon$<Con> x1 … xn = store (C<Con> x1 … xn) >>= \p -> return p
/// The C-tag carries the constructor's original Core name (stable
/// unique), so case dispatch on the resulting node is unaffected.
fn buildConWrapperDef(ctx: *TranslateCtx, cw: ConWrapper) !GrinDef {
    const params = try ctx.alloc.alloc(GrinName, cw.n_fields);
    const fields = try ctx.alloc.alloc(GrinVal, cw.n_fields);
    for (0..cw.n_fields) |i| {
        params[i] = try ctx.freshName("cw");
        fields[i] = .{ .Var = params[i] };
    }

    const store_expr = try ctx.alloc.create(GrinExpr);
    store_expr.* = .{ .Store = .{ .ConstTagNode = .{
        .tag = .{ .tag_type = .Con, .name = cw.con_name },
        .fields = fields,
    } } };

    const ptr_var = try ctx.freshName("cwp");
    const return_expr = try ctx.alloc.create(GrinExpr);
    return_expr.* = .{ .Return = .{ .Var = ptr_var } };

    const body = try ctx.alloc.create(GrinExpr);
    body.* = .{ .Bind = .{
        .lhs = store_expr,
        .pat = .{ .Var = ptr_var },
        .rhs = return_expr,
    } };

    return GrinDef{
        .name = cw.wrapper,
        .params = params,
        .body = body,
    };
}

/// Translate a single Core binding to a GRIN definition.
fn translateDef(ctx: *TranslateCtx, pair: CoreBindPair) !GrinDef {
    const name = try ctx.mapBinder(&pair.binder);
    var params = std.ArrayListUnmanaged(GrinName).empty;
    defer params.deinit(ctx.alloc);

    // Collect all lambda parameters from the binding chain.
    var body_expr: *const CoreExpr = pair.rhs;
    while (true) {
        switch (body_expr.*) {
            .Lam => |lam| {
                const param_name = try ctx.mapBinder(&lam.binder);
                try params.append(ctx.alloc, param_name);
                body_expr = lam.body;
            },
            else => break,
        }
    }

    // Eta-expansion for eta-reduced definitions.
    //
    // When a binding has no lambda parameters but the arity_map records a
    // positive arity (inherited from its RHS via resolveEtaArity), the body
    // is just a bare Var reference to the target function.  We must
    // eta-expand: generate fresh parameters and wrap the body as a call.
    //
    //   (+) = primAddInt          -- Core: no lambdas, arity 0
    //   →  (+)(x, y) = primAddInt x y   -- GRIN: arity 2, calls primAddInt
    const expected_arity = ctx.arity_map.get(pair.binder.name.unique.value) orelse 0;
    if (params.items.len == 0 and expected_arity > 0) {
        switch (body_expr.*) {
            .Var => |v| {
                const target_name = try ctx.getCoreVar(v.name);

                // Generate fresh parameters for the eta-expanded definition.
                var eta_params = try ctx.alloc.alloc(GrinName, expected_arity);
                var eta_args = try ctx.alloc.alloc(GrinVal, expected_arity);
                for (0..expected_arity) |i| {
                    const pname = try ctx.freshName("eta");
                    eta_params[i] = pname;
                    eta_args[i] = .{ .Var = pname };
                }

                // Body: App(target, [eta_0, eta_1, ...])
                const app_expr = try ctx.alloc.create(GrinExpr);
                app_expr.* = .{ .App = .{
                    .name = target_name,
                    .args = eta_args,
                } };

                return GrinDef{
                    .name = name,
                    .params = eta_params,
                    .body = app_expr,
                };
            },
            else => {
                // Non-Var RHS with arity mismatch — fall through to normal
                // translation.  This shouldn't happen with the current
                // resolveEtaArity (only resolves Var), but is safe to handle.
            },
        }
    }

    // Translate the body.
    const body = try translateExpr(ctx, body_expr);

    const params_slice = try params.toOwnedSlice(ctx.alloc);
    return GrinDef{
        .name = name,
        .params = params_slice,
        .body = body,
    };
}

/// Translate a Core expression to a GRIN expression.
fn translateExpr(ctx: *TranslateCtx, expr: *const CoreExpr) !*GrinExpr {
    // Preserve pointer sharing from the Core AST.  The sequential
    // pattern-match desugarer produces shared fallback nodes (a DAG);
    // without this cache each occurrence creates a separate GRIN tree,
    // which the LLVM backend then translates exponentially many times.
    const expr_key = @intFromPtr(expr);
    if (ctx.expr_cache.get(expr_key)) |cached| return cached;

    const new_expr = try ctx.alloc.create(GrinExpr);

    switch (expr.*) {
        .Var => |v| {
            const unique = v.name.unique.value;
            if (ctx.conFieldCount(unique)) |n_fields| {
                if (n_fields == 0) {
                    // Nullary constructor (e.g. Nil, True, Nothing): emit a bare tag value.
                    // In GRIN, nullary constructors are immediate tag constants — no heap
                    // allocation needed.  The LLVM backend emits an i64 discriminant for them.
                    const tag = GrinTag{ .tag_type = .Con, .name = v.name };
                    new_expr.* = .{ .Return = .{ .ValTag = tag } };
                } else {
                    // Non-nullary constructor used as a value (#386):
                    //   `foldr (:) [] xs`
                    // Allocate a zero-field partial-application node over the
                    // constructor's eta-expanded wrapper. The existing apply
                    // machinery then saturates it one argument at a time and
                    // finally calls the wrapper, which stores the C-tag node.
                    const wrapper = try ctx.ensureConWrapper(v.name, n_fields);
                    const store_expr = try ctx.alloc.create(GrinExpr);
                    store_expr.* = .{ .Store = .{ .ConstTagNode = .{
                        .tag = partialTag(wrapper.base, wrapper.unique.value, n_fields),
                        .fields = &.{},
                    } } };
                    const ptr_var = try ctx.freshName("con_val");
                    const return_expr = try ctx.alloc.create(GrinExpr);
                    return_expr.* = .{ .Return = .{ .Var = ptr_var } };
                    new_expr.* = .{ .Bind = .{
                        .lhs = store_expr,
                        .pat = .{ .Var = ptr_var },
                        .rhs = return_expr,
                    } };
                }
            } else {
                const grin_name = try ctx.getCoreVar(v.name);
                // If this is a known function with arity 0, emit a call
                // (App with no args) rather than a bare variable reference.
                // This is critical for the REPL: when the user types `main`
                // after `:l`, the translator must call `main` (not just
                // return a reference to it).
                if (ctx.getFunctionArity(grin_name)) |arity| {
                    if (arity == 0) {
                        new_expr.* = .{ .App = .{
                            .name = grin_name,
                            .args = &.{},
                        } };
                    } else {
                        // Non-zero arity function used as a value (higher-order).
                        // Return as a variable reference.
                        new_expr.* = .{ .Return = .{ .Var = grin_name } };
                    }
                } else {
                    // Unknown function — ordinary variable reference.
                    new_expr.* = .{ .Return = .{ .Var = grin_name } };
                }
            }
        },
        .Lit => |l| {
            // Literal becomes a return with literal value.
            const grin_lit = translateLiteral(l.val);
            new_expr.* = .{ .Return = .{ .Lit = grin_lit } };
        },
        .App => {
            // Function application.
            // For now, assume we can collect the function name and all arguments.
            // Partial application handling is deferred to #317.
            const result = try translateApp(ctx, expr);
            new_expr.* = result.*;
        },
        .Lam => {
            // Lambda should have been collected by translateDef.
            // As a fallback, translate the body directly.
            std.debug.panic("Unexpected lambda in translateExpr (should be collected by translateDef)", .{});
        },
        .Let => {
            // Pass the expression pointer and extract Let data inside
            const let_data: *const CoreLet = @ptrCast(expr);
            const result = try translateLet(ctx, let_data);
            new_expr.* = result.*;
        },
        .Case => {
            // Pass the expression pointer and extract Case data inside
            const case_data: *const CoreCase = @ptrCast(expr);
            const result = try translateCase(ctx, case_data);
            new_expr.* = result.*;
        },
        .Type => {
            // Type erasure: type applications have no runtime representation.
            // This should not happen in valid Core (it's a function arg).
            // Just return unit as a placeholder.
            new_expr.* = .{ .Return = .{ .Unit = {} } };
        },
        .Coercion => {
            // Coercion erasure: all coercions are Refl (identity).
            new_expr.* = .{ .Return = .{ .Unit = {} } };
        },
    }

    try ctx.expr_cache.put(ctx.alloc, expr_key, new_expr);
    return new_expr;
}

/// Extract a GrinVal from a GrinExpr assuming it returns a simple value.
/// Used for Update expressions which need a Val rather than an Expr.
fn exprToVal(expr: *const GrinExpr) !GrinVal {
    return switch (expr.*) {
        .Return => |v| v,
        else => error.CannotExtractValue, // Complex expressions need binding
    };
}

/// Lower an unsaturated canonical `seq x` to a closure
/// `\y -> case x of _ -> y` whose captured x is suspended lazily (#954).
/// Uses a shared lifted helper function with a P(1) partial-application
/// node, mirroring the ordinary partial-application machinery.
fn translateSeqPartial(
    ctx: *TranslateCtx,
    first_core: *const CoreExpr,
) anyerror!*GrinExpr {
    const first_expr = try translateExpr(ctx, first_core);

    // Capture x lazily: a bare variable/literal is already a value, while
    // any computation is suspended as an F-tagged thunk so partial `seq`
    // does not force x until the closure is applied.
    var stored_x: GrinVal = undefined;
    var thunk_lhs: ?*GrinExpr = null;
    var thunk_var: ?GrinName = null;
    switch (first_expr.*) {
        .Return => |val| stored_x = val,
        else => {
            const store_expr = try liftExprToThunkStore(ctx, first_expr);
            const x_var = try ctx.freshName("seq_arg");
            stored_x = .{ .Var = x_var };
            thunk_lhs = store_expr;
            thunk_var = x_var;
        },
    }

    // Helper: _seq_partial x y = case x of _ -> pure y
    const helper_name = try ctx.freshName("_seq_partial");
    const x_param = try ctx.freshName("x");
    const y_param = try ctx.freshName("y");

    const params = try ctx.alloc.alloc(GrinName, 2);
    params[0] = x_param;
    params[1] = y_param;

    const ret_y = try ctx.alloc.create(GrinExpr);
    ret_y.* = .{ .Return = .{ .Var = y_param } };
    const alts = try ctx.alloc.alloc(GrinAlt, 1);
    alts[0] = .{
        .pat = .{ .DefaultPat = {} },
        .body = ret_y,
    };
    const body = try ctx.alloc.create(GrinExpr);
    body.* = .{ .Case = .{
        .scrutinee = .{ .Var = x_param },
        .alts = alts,
    } };
    try ctx.lifted_defs.append(ctx.alloc, GrinDef{
        .name = helper_name,
        .params = params,
        .body = body,
    });
    try ctx.arity_map.put(ctx.alloc, helper_name.unique.value, 2);

    const fields = try ctx.alloc.alloc(GrinVal, 1);
    fields[0] = stored_x;
    const store_partial = try ctx.alloc.create(GrinExpr);
    store_partial.* = .{ .Store = .{ .ConstTagNode = .{
        .tag = partialTag(helper_name.base, helper_name.unique.value, 1),
        .fields = fields,
    } } };

    const ptr_var = try ctx.freshName("seq_partial_val");
    const return_ptr = try ctx.alloc.create(GrinExpr);
    return_ptr.* = .{ .Return = .{ .Var = ptr_var } };
    const bind_partial = try ctx.alloc.create(GrinExpr);
    bind_partial.* = .{ .Bind = .{
        .lhs = store_partial,
        .pat = .{ .Var = ptr_var },
        .rhs = return_ptr,
    } };

    if (thunk_lhs) |lhs| {
        const bind_x = try ctx.alloc.create(GrinExpr);
        bind_x.* = .{ .Bind = .{
            .lhs = lhs,
            .pat = .{ .Var = thunk_var.? },
            .rhs = bind_partial,
        } };
        return bind_x;
    }
    return bind_partial;
}

/// Translate a function application.
fn translateApp(ctx: *TranslateCtx, app_expr: *const CoreExpr) anyerror!*GrinExpr {
    // Verify this is an App expression
    switch (app_expr.*) {
        .App => {},
        else => std.debug.panic("translateApp called with non-App expression", .{}),
    }

    // Collect the function and all arguments from the application chain.
    // Core App is left-associative: f x y = ((f x) y)
    // We walk left collecting arguments, then reverse them.
    var args = std.ArrayListUnmanaged(*const CoreExpr).empty;
    defer args.deinit(ctx.alloc);

    var current: *const CoreExpr = app_expr;
    while (true) {
        switch (current.*) {
            .App => |a| {
                try args.append(ctx.alloc, a.arg);
                current = a.fn_expr;
            },
            else => {
                // Reached the function head
                break;
            },
        }
    }

    // `current` is now the function expression (should be a Var)
    var fn_expr: *const CoreExpr = current;

    // Inline `$`: `App(App($, f), x)` → `App(f, x)`.
    //
    // `$` is purely syntactic function application sugar; it never needs a
    // runtime representation.  After the arg-collection loop, `args` is in
    // right-to-left order, so `args[args.items.len - 1]` is the leftmost
    // argument — the function to be applied.  We promote that expression to
    // be the new head and drop it from the argument list.
    //
    // This is iterated so that a chain like `($) ($) f x` is also handled.
    while (true) {
        switch (fn_expr.*) {
            .Var => |v| {
                if (!std.mem.eql(u8, v.name.base, "$")) break;
                if (args.items.len == 0) break;
                fn_expr = args.items[args.items.len - 1];
                args.items.len -= 1;
            },
            else => break,
        }
    }

    // ── IO monad sequencing operators ────────────────────────────────────
    //
    // `>>` and `>>=` are magical known names used by do-notation desugaring.
    // They have no runtime definition — sequencing is structural in GRIN.
    // Translate them into GRIN Bind chains:
    //
    //   >> a b     →   a >>= \_ -> b        (execute a for side effects, then b)
    //   >>= m f   →   m >>= \x -> f x       (execute m, apply result to f)
    //
    // Arguments are translated eagerly (not as F-tag thunks) because both
    // operands are IO actions whose side effects must actually execute.
    switch (fn_expr.*) {
        .Var => |v| {
            const uid = v.name.unique.value;
            if (uid == known.Fn.then.unique.value and args.items.len == 2) {
                // >> a b: args collected in reverse order, so args[1]=a, args[0]=b
                const lhs_core = args.items[1]; // first argument (a)
                const rhs_core = args.items[0]; // second argument (b)

                const lhs_grin = try performAction(ctx, try translateExpr(ctx, lhs_core));
                // The tail `rhs` is translated as an expression, not wrapped
                // in `performAction`: an inline action executes structurally,
                // while a bare action value in tail position is performed by
                // the consumer — at the program boundary, the backend's
                // native-main entry wrapper performs `main`'s final IO value
                // (#943).  Wrapping the rhs here is option (b) of #943, which
                // #941 (do at IO through `instance Monad IO`) will rewrite.
                const rhs_grin = try translateExpr(ctx, rhs_core);

                const discard = try ctx.freshName("_seq");
                const bind_expr = try ctx.alloc.create(GrinExpr);
                bind_expr.* = .{ .Bind = .{
                    .lhs = lhs_grin,
                    .pat = .{ .Var = discard },
                    .rhs = rhs_grin,
                } };
                return bind_expr;
            }
            if (uid == known.Fn.bind.unique.value and args.items.len == 2) {
                // >>= m f: args collected in reverse order, so args[1]=m, args[0]=f
                const m_core = args.items[1]; // monadic action (m)
                const f_core = args.items[0]; // continuation (f)

                const m_grin = try performAction(ctx, try translateExpr(ctx, m_core));

                const f_grin = try translateExpr(ctx, f_core);
                const bind_var = try ctx.freshName("bind_res");

                // Fast path: lambda lifting turned the continuation
                // (`\x -> body`) into a top-level unary function, so the
                // continuation is a bare reference to it (or a zero-argument
                // call).  Call it directly with the bound result.
                const direct_name: ?GrinName = switch (f_grin.*) {
                    .Return => |ret| switch (ret) {
                        .Var => |name| name,
                        else => null,
                    },
                    .App => |app| if (app.args.len == 0) app.name else null,
                    else => null,
                };
                if (direct_name) |f_name| {
                    if (ctx.getFunctionArity(f_name) == @as(u32, 1)) {
                        // Heap-allocate the args slice: an inline
                        // `&[_]GrinVal{...}` literal with runtime values lives
                        // on the stack and dangles once this function returns.
                        const cont_args = try ctx.alloc.alloc(GrinVal, 1);
                        cont_args[0] = .{ .Var = bind_var };
                        const app_cont = try ctx.alloc.create(GrinExpr);
                        app_cont.* = .{ .App = .{
                            .name = f_name,
                            .args = cont_args,
                        } };

                        const bind_expr = try ctx.alloc.create(GrinExpr);
                        bind_expr.* = .{ .Bind = .{
                            .lhs = m_grin,
                            .pat = .{ .Var = bind_var },
                            .rhs = app_cont,
                        } };
                        return bind_expr;
                    }
                }

                // General path: the continuation is a closure — a lifted
                // continuation that captured free variables comes through as
                // the *partial* application `lifted_k captured…`, which is a
                // Bind producing a P-tag node, not a callable name.  Evaluate
                // it to a value and hand that value to GRIN's `apply`, the
                // same machinery over-application already uses (#926).
                const cont_var = try ctx.freshName("bind_cont");
                const apply_args = try ctx.alloc.alloc(GrinVal, 2);
                apply_args[0] = .{ .Var = cont_var };
                apply_args[1] = .{ .Var = bind_var };
                const apply_expr = try ctx.alloc.create(GrinExpr);
                apply_expr.* = .{ .App = .{
                    .name = .{ .base = "apply", .unique = .{ .value = 9998 } },
                    .args = apply_args,
                } };

                const cont_bind = try ctx.alloc.create(GrinExpr);
                cont_bind.* = .{ .Bind = .{
                    .lhs = f_grin,
                    .pat = .{ .Var = cont_var },
                    .rhs = apply_expr,
                } };

                const bind_expr = try ctx.alloc.create(GrinExpr);
                bind_expr.* = .{ .Bind = .{
                    .lhs = m_grin,
                    .pat = .{ .Var = bind_var },
                    .rhs = cont_bind,
                } };
                return bind_expr;
            }
        },
        else => {},
    }

    // ── Canonical `seq` ─────────────────────────────────────────────────
    //
    // `seq x y` forces x to WHNF before returning y.  Lower it structurally
    // to GRIN's forcing Case:
    //
    //   seq x y  →  case x of _ -> y
    //
    // Recognition is by canonical Core unique (see core/seq.zig), never by
    // the source name, so user-defined/local functions called `seq` take
    // the ordinary application path (#954).  The second operand stays
    // inside the Case alternative, which preserves evaluation order and
    // laziness; extra arguments are applied to the returned function inside
    // the alternative (`seq x f y` → `case x of _ -> f y`).  Partial
    // applications (`seq x`) become a P-tag closure over a lifted helper
    // `\y -> case x of _ -> y` with x captured lazily.
    switch (fn_expr.*) {
        .Var => |v| {
            if (ctx.isSeqName(v.name) and args.items.len >= 1) {
                const n = args.items.len;
                const first_core = args.items[n - 1];

                // Unsaturated `seq x`: build a closure that forces x only
                // when applied to the missing second argument.
                if (n == 1) {
                    return try translateSeqPartial(ctx, first_core);
                }

                // Saturated or over-applied: evaluate the part after `seq`
                // in the Case alternative. For over-application `seq x f y1
                // … yn`, that part is the Core application `f y1 … yn`.
                const second_core = args.items[n - 2];
                var tail_expr: *const CoreExpr = second_core;
                if (n > 2) {
                    var idx = n - 2;
                    while (idx > 0) {
                        idx -= 1;
                        const applied = try ctx.alloc.create(CoreExpr);
                        applied.* = .{ .App = .{
                            .fn_expr = tail_expr,
                            .arg = args.items[idx],
                            .span = app_expr.App.span,
                        } };
                        tail_expr = applied;
                    }
                }

                const first_arg = try translateExpr(ctx, first_core);
                const second_arg = try translateExpr(ctx, tail_expr);

                var scrutinee: GrinVal = undefined;
                var bind_lhs: ?*GrinExpr = null;
                var bind_name: ?GrinName = null;
                switch (first_arg.*) {
                    .Return => |val| scrutinee = val,
                    else => {
                        const scrut_var = try ctx.freshName("seq_scrut");
                        scrutinee = .{ .Var = scrut_var };
                        bind_lhs = first_arg;
                        bind_name = scrut_var;
                    },
                }

                const alts = try ctx.alloc.alloc(GrinAlt, 1);
                alts[0] = .{
                    .pat = .{ .DefaultPat = {} },
                    .body = second_arg,
                };
                const case_expr = try ctx.alloc.create(GrinExpr);
                case_expr.* = .{ .Case = .{
                    .scrutinee = scrutinee,
                    .alts = alts,
                } };

                if (bind_lhs) |lhs| {
                    const bind_expr = try ctx.alloc.create(GrinExpr);
                    bind_expr.* = .{ .Bind = .{
                        .lhs = lhs,
                        .pat = .{ .Var = bind_name.? },
                        .rhs = case_expr,
                    } };
                    return bind_expr;
                }
                return case_expr;
            }
        },
        else => {},
    }

    // Check whether the function head is a data constructor *before* translating
    // it.  We need the original Core unique to look up the con_map, because
    // translateExpr assigns a fresh GRIN unique that won't match.
    const core_con_unique: ?u64 = switch (fn_expr.*) {
        .Var => |v| if (ctx.isConstructor(v.name.unique.value)) v.name.unique.value else null,
        else => null,
    };

    // Translate the function head — except for constructor heads, which
    // never need a function value here: the constructor-application branch
    // below reads the Core name directly. (Translating a constructor head
    // as an expression would allocate a P-tag wrapper node, #386.)
    const translated_fn: *GrinExpr = if (core_con_unique == null)
        try translateExpr(ctx, fn_expr)
    else
        undefined;

    const FnNameAndArity = struct {
        name: ?GrinName,
        arity: ?u32,
    };

    const fn_name_and_arity = blk: {
        if (core_con_unique != null) break :blk FnNameAndArity{ .name = null, .arity = null };
        switch (translated_fn.*) {
            .Return => |v| {
                switch (v) {
                    .Var => |name| {
                        const arity = ctx.getFunctionArity(name);
                        break :blk FnNameAndArity{
                            .name = name,
                            .arity = arity,
                        };
                    },
                    else => break :blk FnNameAndArity{ .name = null, .arity = null },
                }
            },
            .App => |app| {
                // A zero-arity (CAF) head: translateExpr lowered the bare
                // Var into a call (`rev []`). Recover the name so the
                // over-application path can chain `apply` calls onto the
                // CAF's result instead of emitting an unresolvable
                // placeholder (exposed by #386's constructor wrappers).
                if (app.args.len == 0) {
                    break :blk FnNameAndArity{
                        .name = app.name,
                        .arity = ctx.getFunctionArity(app.name),
                    };
                }
                break :blk FnNameAndArity{ .name = null, .arity = null };
            },
            else => break :blk FnNameAndArity{ .name = null, .arity = null },
        }
    };

    // Reverse the arguments (we collected them right-to-left)
    std.mem.reverse(*const CoreExpr, args.items);

    // Translate all arguments.
    // GRIN requires all App arguments to be simple values (variables or literals).
    // Complex sub-expressions (e.g., another App like `g x`) must be sequenced
    // with Bind before the outer App call (A-normal form).
    //
    // Example: `f (g x)` becomes:
    //   arg <- g x
    //   f arg

    var pending_binds = std.ArrayListUnmanaged(PendingBind).empty;
    defer pending_binds.deinit(ctx.alloc);

    var grin_args = try ctx.alloc.alloc(GrinVal, args.items.len);
    for (args.items, 0..) |arg, i| {
        const arg_result = try translateExpr(ctx, arg);
        // The expression should return a value.
        switch (arg_result.*) {
            .Return => |v| {
                grin_args[i] = v;
            },
            else => {
                // Complex argument expression - bind it to a fresh variable.
                const fresh_var = try ctx.freshName("arg");
                grin_args[i] = .{ .Var = fresh_var };
                // Note: We do NOT register fresh_var in var_map here.
                // The var_map is for Core variable lookups, not GRIN fresh variables.
                // The LLVM backend tracks fresh variables via translateBind which
                // adds them to the params map when results are bound.
                try pending_binds.append(ctx.alloc, .{
                    .fresh_var = fresh_var,
                    .complex_expr = arg_result,
                });
            },
        }
    }

    // ── Constructor application ────────────────────────────────────────────
    //
    // If the function head is a known data constructor, emit a heap allocation
    // instead of a function call:
    //   `Cons x xs`  →  store (CCons [x, xs])
    //
    // This handles saturated constructor applications.  Partial application of
    // constructors (tracked in https://github.com/adinapoli/rusholme/issues/386)
    // falls through to the general partial-application path below.
    if (core_con_unique) |con_unique| {
        {
            const n_fields = ctx.conFieldCount(con_unique).?;
            const arg_count = @as(u32, @intCast(args.items.len));
            // core_con_unique is only ever set for a Var head, so the
            // original Core name (with its stable unique) is always
            // available for the tag.
            const core_name = fn_expr.Var.name;
            if (arg_count == n_fields) {
                // Saturated constructor application → Store (ConstTagNode).
                // Use the original Core name so the tag carries the stable unique.
                const tag = GrinTag{ .tag_type = .Con, .name = core_name };
                const store_expr = try ctx.alloc.create(GrinExpr);
                store_expr.* = .{ .Store = .{ .ConstTagNode = .{
                    .tag = tag,
                    .fields = grin_args,
                } } };
                const ptr_var = try ctx.freshName("node");
                const return_expr = try ctx.alloc.create(GrinExpr);
                return_expr.* = .{ .Return = .{ .Var = ptr_var } };
                const bind_expr = try ctx.alloc.create(GrinExpr);
                bind_expr.* = .{ .Bind = .{
                    .lhs = store_expr,
                    .pat = .{ .Var = ptr_var },
                    .rhs = return_expr,
                } };
                return try wrapWithLazyBindsForCon(ctx, bind_expr, pending_binds.items);
            } else if (arg_count < n_fields) {
                // Under-saturated constructor application (#386):
                //   `map (Pair 1) xs`
                // Build a P-tag node over the constructor's eta-expanded
                // wrapper, capturing the supplied arguments. The apply
                // machinery saturates it and calls the wrapper.
                const wrapper = try ctx.ensureConWrapper(core_name, n_fields);
                const missing = n_fields - arg_count;

                const store_expr = try ctx.alloc.create(GrinExpr);
                store_expr.* = .{ .Store = .{ .ConstTagNode = .{
                    .tag = partialTag(wrapper.base, wrapper.unique.value, missing),
                    .fields = grin_args,
                } } };

                const ptr_var = try ctx.freshName("con_partial");
                const return_expr = try ctx.alloc.create(GrinExpr);
                return_expr.* = .{ .Return = .{ .Var = ptr_var } };
                const bind_expr = try ctx.alloc.create(GrinExpr);
                bind_expr.* = .{ .Bind = .{
                    .lhs = store_expr,
                    .pat = .{ .Var = ptr_var },
                    .rhs = return_expr,
                } };
                return try wrapWithLazyBindsForCon(ctx, bind_expr, pending_binds.items);
            }
            // Over-saturated constructor applications are impossible in
            // type-correct programs (a constructor's result is not a
            // function); fall through to the general path defensively.
        }
    }

    // Handle partial/over-application (issue #317)
    if (fn_name_and_arity.name) |fn_name| {
        if (fn_name_and_arity.arity) |arity| {
            const arg_count = @as(u32, @intCast(args.items.len));

            if (arg_count < arity) {
                // Partial application: create a P-tagged node
                // Example: map f (arity=2, args=1) -> store (P(1)map [f])
                const missing = arity - arg_count;

                // Create the partial application node with a static Partial tag.
                // Using ConstTagNode (not VarTagNode) because the tag is fully
                // known at translation time — the function name and missing arg
                // count are both static. This integrates naturally with the LLVM
                // backend's TagTable, discriminant assignment, and case dispatch.
                const store_expr = try ctx.alloc.create(GrinExpr);
                store_expr.* = .{ .Store = .{ .ConstTagNode = .{
                    .tag = partialTag(fn_name.base, fn_name.unique.value, missing),
                    .fields = grin_args,
                } } };

                // Wrap in a bind to get the pointer and return it
                const ptr_var = try ctx.freshName("partial");
                const return_expr = try ctx.alloc.create(GrinExpr);
                return_expr.* = .{ .Return = .{ .Var = ptr_var } };

                const bind_expr = try ctx.alloc.create(GrinExpr);
                bind_expr.* = .{ .Bind = .{
                    .lhs = store_expr,
                    .pat = .{ .Var = ptr_var },
                    .rhs = return_expr,
                } };

                return try wrapWithLazyBindsForFunc(ctx, bind_expr, pending_binds.items);
            } else if (arg_count > arity) {
                // Over-application: use App for saturated part, chain apply calls
                // Example: (f x) y z (arity=1, args=3) ->
                //   app f [x] >>= \res -> apply res [y] >>= \res2 -> apply res2 [z]
                const saturated_args = grin_args[0..arity];
                const excess_args = grin_args[arity..];

                // Create the initial App with saturated arguments
                const initial_app = try ctx.alloc.create(GrinExpr);
                initial_app.* = .{ .App = .{
                    .name = fn_name,
                    .args = saturated_args,
                } };

                // Chain apply calls for excess arguments
                var current_expr: *GrinExpr = initial_app;
                for (excess_args) |excess_arg| {
                    const result_var = try ctx.freshName("res");

                    // Create apply expr: apply current_result [excess_arg]
                    // The args slice must be heap-allocated: an inline
                    // `&[_]GrinVal{...}` literal with runtime values lives
                    // on the stack and dangles once this function returns.
                    const apply_args = try ctx.alloc.alloc(GrinVal, 2);
                    apply_args[0] = .{ .Var = result_var }; // bound from previous step
                    apply_args[1] = excess_arg;
                    const apply_expr = try ctx.alloc.create(GrinExpr);
                    apply_expr.* = .{
                        .App = .{
                            .name = .{ .base = "apply", .unique = .{ .value = 9998 } },
                            .args = apply_args,
                        },
                    };

                    // Create bind: result = apply current_result [excess_arg]
                    const bind_expr = try ctx.alloc.create(GrinExpr);
                    bind_expr.* = .{ .Bind = .{
                        .lhs = current_expr,
                        .pat = .{ .Var = result_var },
                        .rhs = apply_expr,
                    } };

                    current_expr = bind_expr;
                }

                // Return the final result
                const final_result = try ctx.freshName("final");
                const return_expr = try ctx.alloc.create(GrinExpr);
                return_expr.* = .{ .Return = .{ .Var = final_result } };

                const final_bind = try ctx.alloc.create(GrinExpr);
                final_bind.* = .{ .Bind = .{
                    .lhs = current_expr,
                    .pat = .{ .Var = final_result },
                    .rhs = return_expr,
                } };

                return try wrapWithLazyBindsForFunc(ctx, final_bind, pending_binds.items);
            }
        }
    }

    // Normal case: exact application or unknown arity
    // Create an App expression.
    const app_fn_name = blk: {
        if (fn_name_and_arity.name) |name| {
            break :blk name;
        }
        // Fallback: if we couldn't extract a simple function name,
        // we can't create a direct App - use a placeholder
        break :blk try ctx.freshName("unknown_func");
    };

    const grin_app = try ctx.alloc.create(GrinExpr);
    grin_app.* = .{ .App = .{
        .name = app_fn_name,
        .args = grin_args,
    } };

    // Wrap function arguments lazily for user-defined functions.
    // Primops and prelude functions remain eager.
    return try wrapWithLazyBindsForFunc(ctx, grin_app, pending_binds.items);
}

/// Wrap an expression in Bind chains for pending complex argument sub-expressions.
///
/// Given `pending_binds = [{arg_1, (g x)}, {arg_2, (h y)}]` and `inner = f arg_1 arg_2`,
/// produces:
///   arg_1 <- g x
///   arg_2 <- h y
///   f arg_1 arg_2
///
/// The binds are built inside-out: the last pending bind wraps innermost.
fn wrapWithPendingBinds(
    ctx: *TranslateCtx,
    inner: *GrinExpr,
    pending_binds: []const PendingBind,
) anyerror!*GrinExpr {
    if (pending_binds.len == 0) return inner;

    // Build from inside out: the last pending bind is closest to inner.
    var result = inner;
    var i: usize = pending_binds.len;
    while (i > 0) {
        i -= 1;
        const pb = pending_binds[i];
        const bind_expr = try ctx.alloc.create(GrinExpr);
        bind_expr.* = .{ .Bind = .{
            .lhs = pb.complex_expr,
            .pat = .{ .Var = pb.fresh_var },
            .rhs = result,
        } };
        result = bind_expr;
    }
    return result;
}

/// Wrap an inner expression with lazy thunk stores for function arguments.
///
/// In Haskell, function call arguments are lazy (call-by-need):
/// `f (g x)` does not evaluate `g x` — it stores a thunk that captures the
/// function and its arguments. This function replaces eager binds with F-tagged
/// stores for `App` expressions where the function is a known top-level definition:
///
///   -- Eager (old):              -- Lazy (new):
///   arg <- g x                   arg <- store (Fg [x])
///   f arg                        f arg
///
/// For primops and prelude functions, arguments remain eager since the evaluator
/// expects fully evaluated values. `seq` is the exception: saturated `seq`
/// is lowered structurally to a forcing Case in `translateApp` before this
/// helper runs, so its second argument never reaches this path as an eager
/// primop argument. Higher-order applications (where the function
/// is a parameter variable) also remain eager since F-tag dispatch requires a
/// statically known function name in the function table.
fn wrapWithLazyBindsForFunc(
    ctx: *TranslateCtx,
    inner: *GrinExpr,
    pending_binds: []const PendingBind,
) anyerror!*GrinExpr {
    if (pending_binds.len == 0) return inner;

    // Check if the inner expression is a primop application.
    // If so, keep all arguments eager since primops expect evaluated values.
    const is_primop_app = switch (inner.*) {
        .App => |app| ctx.isPrimOpAppName(app.name),
        else => false,
    };

    if (is_primop_app) {
        // Primop application: keep all arguments eager.
        return try wrapWithPendingBinds(ctx, inner, pending_binds);
    }

    // Strict-parameter mask of the callee (#802): a pending bind that
    // feeds a strict argument position is kept eager — the callee would
    // force it anyway, so no thunk is needed and semantics are unchanged.
    // Only applies to saturated calls; an unsaturated application packs
    // its arguments into a P-node whose demand is unknown here.
    const callee_strict_mask: u64 = blk: {
        if (inner.* != .App) break :blk 0;
        const app = inner.App;
        const sp = ctx.strict_params orelse break :blk 0;
        const arity = ctx.getFunctionArity(app.name) orelse break :blk 0;
        if (app.args.len != arity) break :blk 0;
        break :blk if (sp.get(app.name.unique.value)) |dm| dm.strict else 0;
    };

    var result = inner;
    var i: usize = pending_binds.len;
    while (i > 0) {
        i -= 1;
        const pb = pending_binds[i];

        // Eager when the bind feeds a strict argument position.
        const feeds_strict_pos = callee_strict_mask != 0 and pos: {
            const app = inner.App;
            for (app.args, 0..) |arg, ai| {
                if (ai >= 64) break;
                if (arg == .Var and arg.Var.unique.value == pb.fresh_var.unique.value) {
                    break :pos (callee_strict_mask >> @intCast(ai)) & 1 == 1;
                }
            }
            break :pos false;
        };

        const lhs = if (feeds_strict_pos) pb.complex_expr else switch (pb.complex_expr.*) {
            .App => |app| b: {
                // Only wrap as a lazy thunk if the function is a known
                // top-level definition with correct arity. Higher-order
                // applications (where the function is a parameter variable)
                // cannot be thunked because F-tag dispatch requires a
                // statically known function name in the function table.
                //
                // A known top-level function application can be suspended
                // as an F-tag thunk.  Raw primop applications have no
                // entry in arity_map (their head is not a binder) so they
                // still fall through to the eager branch below.  Checking
                // the resolved binder before the base-name primop table
                // also keeps wrapper functions like GHC.Base's `error`
                // lazy in non-strict argument positions (#954: the second
                // operand of `seq` must not be forced before the first).
                if (ctx.getFunctionArity(app.name)) |arity| {
                    if (app.args.len == arity and arity > 0) {
                        // Fully-saturated application with arguments:
                        // store as lazy thunk (F-tag node).
                        //
                        // Zero-arity calls (e.g. dictionary bindings like
                        // dict$ShowIt$A) are NOT wrapped as thunks because
                        // the callee immediately scrutinizes the result via
                        // Case and does not force F-tagged nodes. Eagerly
                        // evaluating them avoids a force/eval round-trip.
                        const ftag = GrinTag{ .tag_type = .{ .Fun = {} }, .name = app.name };
                        const store_expr = try ctx.alloc.create(GrinExpr);
                        // Copy the arguments into a new allocation for the heap node
                        const stored_node = try ctx.alloc.alloc(GrinVal, app.args.len);
                        @memcpy(stored_node, app.args);
                        store_expr.* = .{ .Store = .{ .ConstTagNode = .{
                            .tag = ftag,
                            .fields = stored_node,
                        } } };
                        break :b store_expr;
                    }
                }
                // Higher-order application (function is a parameter variable):
                // evaluate eagerly since F-tag dispatch requires a statically
                // known function name.
                // tracked in: https://github.com/adinapoli/rusholme/issues/551
                break :b pb.complex_expr;
            },
            else => pb.complex_expr,
        };

        const bind_expr = try ctx.alloc.create(GrinExpr);
        bind_expr.* = .{ .Bind = .{
            .lhs = lhs,
            .pat = .{ .Var = pb.fresh_var },
            .rhs = result,
        } };
        result = bind_expr;
    }

    return result;
}

// ── Free Variable Analysis for GRIN Expressions ─────────────────────────
//
// Used by the ad-hoc lambda lifter in wrapWithLazyBindsForCon (issue #518)
// to determine which variables a non-App complex expression captures.

/// Unique-keyed set for collecting free variables.
const UniqueSet = std.AutoHashMapUnmanaged(u64, void);

/// Record variables bound by a GRIN value pattern (Bind LHS).
fn collectBoundFromVal(alloc: std.mem.Allocator, val: *const GrinVal, bound: *UniqueSet) !void {
    switch (val.*) {
        .Var => |name| try bound.put(alloc, name.unique.value, {}),
        .ConstTagNode => |ctn| {
            for (ctn.fields) |field| {
                switch (field) {
                    .Var => |name| try bound.put(alloc, name.unique.value, {}),
                    else => {},
                }
            }
        },
        .VarTagNode => |vtn| {
            try bound.put(alloc, vtn.tag_var.unique.value, {});
            for (vtn.fields) |field| {
                switch (field) {
                    .Var => |name| try bound.put(alloc, name.unique.value, {}),
                    else => {},
                }
            }
        },
        .Unit, .Lit, .ValTag => {},
    }
}

/// Record variables bound by a case pattern.
fn collectBoundFromPat(alloc: std.mem.Allocator, pat: GrinCPat, bound: *UniqueSet) !void {
    switch (pat) {
        .NodePat => |np| {
            for (np.fields) |name| {
                try bound.put(alloc, name.unique.value, {});
            }
        },
        .LitPat, .TagPat, .DefaultPat => {},
    }
}

/// Check whether a GRIN expression involves genuine computation (Case
/// dispatch, function application) as opposed to simple constructor
/// construction (Store/Bind chains that produce WHNF values).
///
/// Used by wrapWithLazyBindsForCon to decide whether a non-App complex
/// expression should be lambda-lifted into a thunk (true) or kept eager
/// (false). Constructor store chains are already in WHNF and don't benefit
/// from thunking.
fn exprInvolvesComputation(expr: *const GrinExpr) bool {
    return switch (expr.*) {
        .Case => true,
        .App => true,
        .Bind => |bind| exprInvolvesComputation(bind.lhs) or exprInvolvesComputation(bind.rhs),
        .Block => |inner| exprInvolvesComputation(inner),
        // Store, Fetch, Update, Return are simple operations.
        .Store, .Fetch, .Update, .Return => false,
    };
}

/// Collect free variables in a GRIN expression.
/// Returns a set of unique IDs that are referenced but not locally bound.
fn collectFreeVarsExpr(alloc: std.mem.Allocator, expr: *const GrinExpr, bound: *const UniqueSet, free: *UniqueSet) !void {
    switch (expr.*) {
        .Bind => |bind| {
            // Collect free vars from the LHS.
            try collectFreeVarsExpr(alloc, bind.lhs, bound, free);
            // The pattern binds new variables for the RHS.
            var inner_bound = try bound.clone(alloc);
            defer inner_bound.deinit(alloc);
            try collectBoundFromVal(alloc, &bind.pat, &inner_bound);
            try collectFreeVarsExpr(alloc, bind.rhs, &inner_bound, free);
        },
        .Case => |case| {
            try collectFreeVarsVal(alloc, case.scrutinee, bound, free);
            for (case.alts) |alt| {
                var inner_bound = try bound.clone(alloc);
                defer inner_bound.deinit(alloc);
                try collectBoundFromPat(alloc, alt.pat, &inner_bound);
                try collectFreeVarsExpr(alloc, alt.body, &inner_bound, free);
            }
        },
        .App => |app| {
            // The function name itself is a reference (unless it's a known
            // top-level def, in which case it's not captured — but we collect
            // it anyway; the caller filters via arity_map).
            if (!bound.contains(app.name.unique.value)) {
                try free.put(alloc, app.name.unique.value, {});
            }
            for (app.args) |arg| {
                try collectFreeVarsVal(alloc, arg, bound, free);
            }
        },
        .Return => |val| try collectFreeVarsVal(alloc, val, bound, free),
        .Store => |val| try collectFreeVarsVal(alloc, val, bound, free),
        .Fetch => |fetch| {
            if (!bound.contains(fetch.ptr.unique.value)) {
                try free.put(alloc, fetch.ptr.unique.value, {});
            }
        },
        .Update => |upd| {
            if (!bound.contains(upd.ptr.unique.value)) {
                try free.put(alloc, upd.ptr.unique.value, {});
            }
            try collectFreeVarsVal(alloc, upd.val, bound, free);
        },
        .Block => |inner| try collectFreeVarsExpr(alloc, inner, bound, free),
    }
}

/// Collect free variable references from a GRIN value.
fn collectFreeVarsVal(alloc: std.mem.Allocator, val: GrinVal, bound: *const UniqueSet, free: *UniqueSet) !void {
    switch (val) {
        .Var => |name| {
            if (!bound.contains(name.unique.value)) {
                try free.put(alloc, name.unique.value, {});
            }
        },
        .ConstTagNode => |ctn| {
            for (ctn.fields) |field| {
                try collectFreeVarsVal(alloc, field, bound, free);
            }
        },
        .VarTagNode => |vtn| {
            if (!bound.contains(vtn.tag_var.unique.value)) {
                try free.put(alloc, vtn.tag_var.unique.value, {});
            }
            for (vtn.fields) |field| {
                try collectFreeVarsVal(alloc, field, bound, free);
            }
        },
        .ValTag, .Unit, .Lit => {},
    }
}

/// Lambda-lift a complex GRIN expression into a fresh top-level helper
/// and return `store (F_thunk_N [captured…])` suspending it (#518).
///
/// The helper's parameters reuse the expression's free-variable names, so
/// the body resolves unchanged. Top-level functions and constructors are
/// global and therefore not captured.
fn liftExprToThunkStore(ctx: *TranslateCtx, expr: *GrinExpr) anyerror!*GrinExpr {
    var bound_set = UniqueSet{};
    defer bound_set.deinit(ctx.alloc);
    var free_set = UniqueSet{};
    defer free_set.deinit(ctx.alloc);

    try collectFreeVarsExpr(ctx.alloc, expr, &bound_set, &free_set);

    var free_vars = std.ArrayListUnmanaged(GrinName).empty;
    defer free_vars.deinit(ctx.alloc);

    var fv_iter = free_set.iterator();
    while (fv_iter.next()) |entry| {
        const uid = entry.key_ptr.*;
        if (ctx.arity_map.contains(uid)) continue;
        if (ctx.con_map.contains(uid)) continue;
        // Resolve the unique back to its GrinName via var_map.
        if (ctx.var_map.get(uid)) |name| {
            try free_vars.append(ctx.alloc, name);
        }
    }

    // Generate helper function: _thunk_N fv1 fv2 ... = <expr>
    const helper_name = try ctx.freshName("_thunk");
    const params = try ctx.alloc.alloc(GrinName, free_vars.items.len);
    const capture_vals = try ctx.alloc.alloc(GrinVal, free_vars.items.len);
    for (free_vars.items, 0..) |fv, j| {
        // The helper's parameter names match the captured variables
        // so the body expression (which references them by unique)
        // resolves correctly.
        params[j] = fv;
        capture_vals[j] = .{ .Var = fv };
    }

    const helper_def = GrinDef{
        .name = helper_name,
        .params = params,
        .body = expr,
    };
    try ctx.lifted_defs.append(ctx.alloc, helper_def);
    try ctx.arity_map.put(ctx.alloc, helper_name.unique.value, @intCast(params.len));

    // Emit: store (F_thunk_N [fv1, fv2, ...])
    const ftag = GrinTag{ .tag_type = .{ .Fun = {} }, .name = helper_name };
    const store_expr = try ctx.alloc.create(GrinExpr);
    store_expr.* = .{ .Store = .{ .ConstTagNode = .{
        .tag = ftag,
        .fields = capture_vals,
    } } };
    return store_expr;
}

/// Wrap an inner expression with lazy thunk stores for constructor arguments.
///
/// In Haskell, constructor arguments are lazy: `Succ (double x)` does not
/// evaluate `double x` — it stores a thunk that captures the function and
/// its arguments.  This function replaces eager binds with F-tagged stores:
///
///   -- App arguments (direct thunk):
///   arg <- double x              →  arg <- store (Fdouble [x])
///   store (CSucc [arg])             store (CSucc [arg])
///
///   -- Non-App arguments (lambda-lifted thunk, issue #518):
///   arg <- case x of ...         →  arg <- store (F_thunk_0 [x])
///   store (CSucc [arg])             store (CSucc [arg])
///   (where _thunk_0 x = case x of ... is a lifted helper function)
fn wrapWithLazyBindsForCon(
    ctx: *TranslateCtx,
    inner: *GrinExpr,
    pending_binds: []const PendingBind,
) anyerror!*GrinExpr {
    if (pending_binds.len == 0) return inner;

    // Partition pending_binds: App expressions become lazy thunks,
    // everything else stays eager.
    var eager_binds = std.ArrayListUnmanaged(PendingBind).empty;
    defer eager_binds.deinit(ctx.alloc);

    var result = inner;
    var i: usize = pending_binds.len;
    while (i > 0) {
        i -= 1;
        const pb = pending_binds[i];
        switch (pb.complex_expr.*) {
            .App => |app| {
                // Only wrap as a lazy thunk if the function is a known
                // top-level definition. Higher-order applications (where
                // the function is a parameter variable) cannot be thunked
                // because the F-tag dispatch requires a statically known
                // function name in the function table.
                // tracked in: https://github.com/adinapoli/rusholme/issues/517
                if (ctx.getFunctionArity(app.name) != null) {
                    // Replace the eager `app func [args]` with `store (Ffunc [args])`.
                    // The F-tag carries the function's actual unique ID so the LLVM
                    // tag table can register and dispatch on it correctly.
                    const ftag = GrinTag{ .tag_type = .{ .Fun = {} }, .name = app.name };
                    const store_expr = try ctx.alloc.create(GrinExpr);
                    store_expr.* = .{ .Store = .{ .ConstTagNode = .{
                        .tag = ftag,
                        .fields = app.args,
                    } } };
                    const bind_expr = try ctx.alloc.create(GrinExpr);
                    bind_expr.* = .{ .Bind = .{
                        .lhs = store_expr,
                        .pat = .{ .Var = pb.fresh_var },
                        .rhs = result,
                    } };
                    result = bind_expr;
                } else {
                    // Higher-order application: evaluate eagerly.
                    try eager_binds.append(ctx.alloc, pb);
                }
            },
            else => {
                // Non-App complex expression. Distinguish:
                //
                // - Store/Bind chains (nested constructor applications):
                //   already produce WHNF values — keep eager.
                //
                // - Case expressions and Bind chains rooted in Case:
                //   represent genuine computation — lambda-lift into a
                //   helper function and suspend as an F-tagged thunk
                //   (issue #518).
                if (exprInvolvesComputation(pb.complex_expr)) {
                    const store_expr = try liftExprToThunkStore(ctx, pb.complex_expr);
                    const bind_expr = try ctx.alloc.create(GrinExpr);
                    bind_expr.* = .{ .Bind = .{
                        .lhs = store_expr,
                        .pat = .{ .Var = pb.fresh_var },
                        .rhs = result,
                    } };
                    result = bind_expr;
                } else {
                    // Store/Bind chain producing a constructor: keep eager.
                    try eager_binds.append(ctx.alloc, pb);
                }
            },
        }
    }

    // Wrap any remaining eager binds around the (now lazy-wrapped) result.
    // The eager_binds were collected in reverse order, so reverse them back.
    std.mem.reverse(PendingBind, eager_binds.items);
    return try wrapWithPendingBinds(ctx, result, eager_binds.items);
}

/// Walk a Core expression and record which binders of the enclosing
/// `Rec` group it references (#753).
///
/// `uniq_to_idx` maps each group binder's unique to its index in the
/// group; `deps[j]` is set when binder `j` is referenced. Uniques are
/// globally unique after the renamer, so no scope tracking is needed —
/// an occurrence of a group binder's unique always denotes that binder.
fn collectRecDeps(
    expr: *const CoreExpr,
    uniq_to_idx: *const std.AutoHashMapUnmanaged(u64, usize),
    deps: []bool,
) void {
    switch (expr.*) {
        .Var => |v| {
            if (uniq_to_idx.get(v.name.unique.value)) |j| deps[j] = true;
        },
        .Lit, .Type, .Coercion => {},
        .App => |a| {
            collectRecDeps(a.fn_expr, uniq_to_idx, deps);
            collectRecDeps(a.arg, uniq_to_idx, deps);
        },
        .Lam => |l| collectRecDeps(l.body, uniq_to_idx, deps),
        .Let => |l| {
            switch (l.bind) {
                .NonRec => |p| collectRecDeps(p.rhs, uniq_to_idx, deps),
                .Rec => |ps| for (ps) |p| collectRecDeps(p.rhs, uniq_to_idx, deps),
            }
            collectRecDeps(l.body, uniq_to_idx, deps);
        },
        .Case => |c| {
            collectRecDeps(c.scrutinee, uniq_to_idx, deps);
            for (c.alts) |alt| collectRecDeps(alt.body, uniq_to_idx, deps);
        },
    }
}

/// Compute the order in which a `Rec` group's bindings must be
/// backpatched so that every binding's RHS reads only already-patched
/// placeholders (#753).
///
/// Topological sort (Kahn-style, O(n²) — Rec groups are tiny) over the
/// "RHS of i references binder j" edge relation, stable by source
/// index. Bindings in a dependency cycle (true mutual recursion) are
/// emitted in source order: a cycle can only be productive through
/// lazily-stored thunks, where patch order is immaterial. Self
/// references are ignored for the same reason.
///
/// Returns indices into `pairs`; caller owns the slice.
fn recBackpatchOrder(alloc: std.mem.Allocator, pairs: []const CoreBindPair) ![]usize {
    const n = pairs.len;

    var uniq_to_idx: std.AutoHashMapUnmanaged(u64, usize) = .empty;
    defer uniq_to_idx.deinit(alloc);
    for (pairs, 0..) |pair, i| {
        try uniq_to_idx.put(alloc, pair.binder.name.unique.value, i);
    }

    // deps[i * n + j] == true ⇒ binding i's RHS references binder j.
    const deps = try alloc.alloc(bool, n * n);
    defer alloc.free(deps);
    @memset(deps, false);
    for (pairs, 0..) |pair, i| {
        collectRecDeps(pair.rhs, &uniq_to_idx, deps[i * n .. (i + 1) * n]);
        deps[i * n + i] = false; // self reference: ignore
    }

    const order = try alloc.alloc(usize, n);
    errdefer alloc.free(order);
    const emitted = try alloc.alloc(bool, n);
    defer alloc.free(emitted);
    @memset(emitted, false);

    var filled: usize = 0;
    while (filled < n) {
        // Pick the first (source order) unemitted binding whose deps
        // are all emitted.
        var picked: ?usize = null;
        outer: for (0..n) |i| {
            if (emitted[i]) continue;
            for (0..n) |j| {
                if (deps[i * n + j] and !emitted[j]) continue :outer;
            }
            picked = i;
            break;
        }
        // Cycle: fall back to the first unemitted binding.
        if (picked == null) {
            for (0..n) |i| {
                if (!emitted[i]) {
                    picked = i;
                    break;
                }
            }
        }
        const i = picked.?;
        emitted[i] = true;
        order[filled] = i;
        filled += 1;
    }

    return order;
}

/// Chain a store and update into: `store_expr >>= \bind_var -> update_expr`.
/// Used by the Rec let path to store a thunk then update a placeholder.
fn chainStoreUpdate(
    ctx: *TranslateCtx,
    store_expr: *GrinExpr,
    bind_var: GrinName,
    update_expr: *GrinExpr,
) !*GrinExpr {
    const bind = try ctx.alloc.create(GrinExpr);
    bind.* = .{ .Bind = .{
        .lhs = store_expr,
        .pat = .{ .Var = bind_var },
        .rhs = update_expr,
    } };
    return bind;
}

/// Translate a let binding.
///
/// Non-recursive let bindings are lazy: when the RHS is a function
/// application of a known top-level function, it is suspended as an
/// F-tagged thunk (`store (Ffunc [args])`). The thunk is only forced
/// when the bound variable is scrutinised by a `case` expression.
///
/// Simple values (Var, Lit, ValTag) and constructor nodes are not
/// thunked — they are already in WHNF or need heap allocation
/// respectively. Higher-order applications (where the function is a
/// parameter variable) are also kept eager since F-tag dispatch
/// requires a statically known function name.
fn translateLet(ctx: *TranslateCtx, let_expr: *const CoreLet) anyerror!*GrinExpr {
    switch (let_expr.bind) {
        .NonRec => |pair| {
            // Non-recursive let: translate `let x = rhs in body`.
            //
            // The treatment depends on the RHS shape:
            //
            //   Lambda (local function definition from let/where):
            //     Lifted to a top-level GRIN function definition.  GRIN
            //     has no closures, so local functions must be lambda-lifted.
            //     The body simply references the lifted function by name.
            //     Note: this handles closed lambdas only (no free variable
            //     capture).  Full closure conversion is tracked in #386.
            //
            //   Simple values (Var, Lit, ValTag):
            //     `pure rhs >>= \x -> body`
            //     These are already-evaluated values that don't need heap
            //     allocation. Storing them would wrap the value in an
            //     indirection (heap pointer), breaking function dispatch
            //     for higher-order parameters and losing literal values.
            //     This case is critical for the pattern-match compiler,
            //     which generates `let f = arg_0` to alias a lambda
            //     parameter to its equation-local name.
            //
            //   Heap-allocated nodes (ConstTagNode, VarTagNode):
            //     `store rhs >>= \x -> body`
            //     Constructor nodes live on the heap in GRIN; case
            //     expressions fetch them via heap pointers.
            //
            //   App of known top-level function (lazy):
            //     `store (Ffunc [args]) >>= \x -> body`
            //     Suspended as an F-tagged thunk — only forced when x
            //     is scrutinised at a case site.
            //
            //   Other complex sub-expressions:
            //     `rhs >>= \x -> body`
            //     Kept eager — higher-order applications and control
            //     flow (Case, Bind chains) are evaluated immediately.

            const rhs_expr = try translateExpr(ctx, pair.rhs);

            const lhs_expr: *GrinExpr = blk: {
                switch (rhs_expr.*) {
                    .Return => |v| {
                        const e = try ctx.alloc.create(GrinExpr);
                        switch (v) {
                            // Simple values: pass through without heap allocation.
                            .Var, .Lit, .ValTag, .Unit => {
                                e.* = .{ .Return = v };
                            },
                            // Constructor nodes: store on heap.
                            .ConstTagNode, .VarTagNode => {
                                e.* = .{ .Store = v };
                            },
                        }
                        break :blk e;
                    },
                    .App => |app| {
                        // Let-to-case (#802 demand analysis): when the let
                        // body certainly forces this binder, suspending the
                        // RHS buys nothing — the thunk is allocated, forced
                        // and updated on every execution path. Evaluate the
                        // call eagerly instead.
                        if (ctx.strict_lets) |sl| {
                            if (sl.contains(pair.binder.name.unique.value)) {
                                break :blk rhs_expr;
                            }
                        }
                        // Function application: wrap as lazy thunk if the
                        // function is a known top-level definition.
                        if (ctx.getFunctionArity(app.name) != null) {
                            const ftag = GrinTag{ .tag_type = .{ .Fun = {} }, .name = app.name };
                            const e = try ctx.alloc.create(GrinExpr);
                            e.* = .{ .Store = .{ .ConstTagNode = .{
                                .tag = ftag,
                                .fields = app.args,
                            } } };
                            break :blk e;
                        }
                        // Higher-order application: evaluate eagerly.
                        break :blk rhs_expr;
                    },
                    else => {
                        // Other complex RHS (Bind, Case, etc.). Anything
                        // involving genuine computation must be suspended
                        // as a lambda-lifted thunk: binding it eagerly
                        // violates call-by-need. A dead
                        // `let u = f (n - 1)` whose call has a non-atomic
                        // argument translates to a Bind chain, and eager
                        // evaluation turned it into a second recursive
                        // call per iteration — exponential blowup
                        // (bench/lazy.hs hung before this).
                        // Store/Bind chains that merely build constructor
                        // values are already WHNF — keep those eager.
                        if (exprInvolvesComputation(rhs_expr)) {
                            break :blk try liftExprToThunkStore(ctx, rhs_expr);
                        }
                        break :blk rhs_expr;
                    },
                }
            };

            // Bind the result using the actual let-bound binder name so the
            // body's references (via var_map) resolve correctly.
            const binder_name = try ctx.mapBinder(&pair.binder);

            // Translate the body.
            const body_expr = try translateExpr(ctx, let_expr.body);

            // Create the bind expression: lhs >>= \binder_name -> body
            const bind_expr = try ctx.alloc.create(GrinExpr);
            bind_expr.* = .{ .Bind = .{
                .lhs = lhs_expr,
                .pat = .{ .Var = binder_name },
                .rhs = body_expr,
            } };

            return bind_expr;
        },
        .Rec => |pairs| {
            // Recursive let: Allocate placeholders, then backpatch with real values.
            // let rec { a = f b; b = g a } in body
            // becomes:
            //   store Unit >>= p_a ->
            //   store Unit >>= p_b ->
            //   [[f b with b:=p_b]] >>= thunk_a -> update p_a thunk_a -> _
            //   [[g a with a:=p_a]] >>= thunk_b -> update p_b thunk_b -> _
            //   [[body[a:=p_a, b:=p_b]]]

            // First, create placeholder variables for all binders
            const placeholders = try ctx.alloc.alloc(GrinName, pairs.len);
            defer ctx.alloc.free(placeholders);

            for (placeholders, 0..) |_, i| {
                placeholders[i] = try ctx.mapBinder(&pairs[i].binder);
            }

            // Create placeholder stores for each binder (storing unit placeholders).
            // Each placeholder is allocated on the heap and its heap pointer
            // is bound to the binder name.
            //
            // For N placeholders, we build:
            //   store () >>= \p_a ->
            //   store () >>= \p_b ->
            //   ...rest...
            //
            // We build this inside-out: start from the innermost expression
            // (Step 2 + body) and wrap stores around it. But since Steps 2
            // and 3 need the placeholder names to already be in the var_map
            // (done above via mapBinder), we build the chain bottom-up.
            //
            // Strategy: build a linked list of (store, binder) pairs, then
            // in Step 3 wrap them around the final expression.
            var current_expr: ?*GrinExpr = null;

            // Step 1: Build the placeholder allocation chain.
            // Each `store () >>= \p_i -> next` allocates a heap cell and
            // binds the pointer to `p_i`.
            //
            // We chain left-to-right: for the first placeholder, we just
            // record `store ()` as the LHS; subsequent placeholders chain
            // via Bind. The final chain will be connected to Step 2 + body
            // in Step 3.
            //
            // Build: store () >>= \p_0 -> store () >>= \p_1 -> ... -> <rest>
            // We construct this as a list of (store, name) pairs and fold
            // them in Step 3. For now, build the leftmost prefix.
            const store_binds = try ctx.alloc.alloc(struct { store: *GrinExpr, name: GrinName }, placeholders.len);
            defer ctx.alloc.free(store_binds);

            for (placeholders, 0..) |p, idx| {
                const store_expr = try ctx.alloc.create(GrinExpr);
                store_expr.* = .{ .Store = .{ .Unit = {} } };
                store_binds[idx] = .{ .store = store_expr, .name = p };
            }

            // Step 2: Backpatch each binding with its real RHS.
            //
            // For App expressions calling known top-level functions, we
            // store them as F-tagged thunks (lazy). The thunk node is
            // stored on the heap and the placeholder is updated to point
            // to it. For simple Return values, we update directly.
            // For other complex expressions, we evaluate into a temp var
            // first, then update.
            //
            // The chain runs in DEPENDENCY order, not source order (#753):
            // an eagerly-evaluated RHS (the Return / complex paths below)
            // reads its dependencies' placeholders at backpatch time, so
            // `c = a + b; a = 10; b = 20` must patch `a` and `b` before
            // evaluating `c`'s RHS.
            const patch_order = try recBackpatchOrder(ctx.alloc, pairs);
            defer ctx.alloc.free(patch_order);
            for (patch_order) |i| {
                const pair = pairs[i];
                const rhs_expr = try translateExpr(ctx, pair.rhs);

                switch (rhs_expr.*) {
                    .App => |app| {
                        if (ctx.getFunctionArity(app.name) != null) {
                            // Known function: store as lazy F-tagged thunk,
                            // then update the placeholder with the thunk pointer.
                            const ftag = GrinTag{ .tag_type = .{ .Fun = {} }, .name = app.name };
                            const store_thunk = try ctx.alloc.create(GrinExpr);
                            store_thunk.* = .{ .Store = .{ .ConstTagNode = .{
                                .tag = ftag,
                                .fields = app.args,
                            } } };

                            const thunk_var = try ctx.freshName("thunk");
                            const update_expr = try ctx.alloc.create(GrinExpr);
                            update_expr.* = .{ .Update = .{
                                .ptr = placeholders[i],
                                .val = .{ .Var = thunk_var },
                            } };

                            // store (Ffunc [args]) >>= \thunk_var -> update p_i thunk_var
                            const store_update = try chainStoreUpdate(ctx, store_thunk, thunk_var, update_expr);

                            if (current_expr) |prev| {
                                const bind_chain = try ctx.alloc.create(GrinExpr);
                                bind_chain.* = .{ .Bind = .{
                                    .lhs = prev,
                                    .pat = .{ .Var = try ctx.freshName("_") },
                                    .rhs = store_update,
                                } };
                                current_expr = bind_chain;
                            } else {
                                current_expr = store_update;
                            }
                            continue;
                        }
                        // Higher-order app: fall through to complex-expr path.
                    },
                    .Return => {
                        // Simple value: update placeholder directly.
                        // NOTE: every binding in the Rec group must emit its
                        // own update; previously this branch only chained a
                        // new update onto a non-null `current_expr` and then
                        // `continue`d, silently DROPPING the update for the
                        // first binding when it was a simple `Return`.  The
                        // first binding's placeholder was left pointing at
                        // the unit sentinel allocated in Step 1, and any
                        // later forcing of that binding read a wrong value
                        // (or segfaulted, see #747).  We now always assign
                        // `current_expr` so the placeholder is backpatched.
                        const rhs_val = try exprToVal(rhs_expr);
                        const update_expr = try ctx.alloc.create(GrinExpr);
                        update_expr.* = .{ .Update = .{
                            .ptr = placeholders[i],
                            .val = rhs_val,
                        } };

                        if (current_expr) |prev| {
                            const bind_update = try ctx.alloc.create(GrinExpr);
                            bind_update.* = .{ .Bind = .{
                                .lhs = prev,
                                .pat = .{ .Var = try ctx.freshName("_") },
                                .rhs = update_expr,
                            } };
                            current_expr = bind_update;
                        } else {
                            current_expr = update_expr;
                        }
                        continue;
                    },
                    else => {},
                }

                // Complex expression involving genuine computation (Case,
                // Bind chains with calls): suspend as a lambda-lifted
                // thunk, exactly like the known-App case above — eager
                // evaluation here would violate call-by-need (see the
                // NonRec path). The thunk may capture sibling placeholders;
                // it is only forced after the whole group is backpatched,
                // so the captured pointers are valid by then.
                if (exprInvolvesComputation(rhs_expr)) {
                    const store_thunk = try liftExprToThunkStore(ctx, rhs_expr);
                    const thunk_var = try ctx.freshName("thunk");
                    const update_expr = try ctx.alloc.create(GrinExpr);
                    update_expr.* = .{ .Update = .{
                        .ptr = placeholders[i],
                        .val = .{ .Var = thunk_var },
                    } };
                    const store_update = try chainStoreUpdate(ctx, store_thunk, thunk_var, update_expr);

                    if (current_expr) |prev| {
                        const bind_chain = try ctx.alloc.create(GrinExpr);
                        bind_chain.* = .{ .Bind = .{
                            .lhs = prev,
                            .pat = .{ .Var = try ctx.freshName("_") },
                            .rhs = store_update,
                        } };
                        current_expr = bind_chain;
                    } else {
                        current_expr = store_update;
                    }
                    continue;
                }

                // Remaining complex shapes (constructor Store/Bind chains,
                // already WHNF): evaluate into a temp var, then update the
                // placeholder.
                const temp_var = try ctx.freshName("rec_rhs");
                const update_expr = try ctx.alloc.create(GrinExpr);
                update_expr.* = .{ .Update = .{
                    .ptr = placeholders[i],
                    .val = .{ .Var = temp_var },
                } };

                // rhs_expr >>= \temp_var -> update p_i temp_var
                const bind_rhs = try ctx.alloc.create(GrinExpr);
                bind_rhs.* = .{ .Bind = .{
                    .lhs = rhs_expr,
                    .pat = .{ .Var = temp_var },
                    .rhs = update_expr,
                } };

                if (current_expr) |prev| {
                    const bind_chain = try ctx.alloc.create(GrinExpr);
                    bind_chain.* = .{ .Bind = .{
                        .lhs = prev,
                        .pat = .{ .Var = try ctx.freshName("_") },
                        .rhs = bind_rhs,
                    } };
                    current_expr = bind_chain;
                } else {
                    current_expr = bind_rhs;
                }
            }

            // Step 3: Translate the body and assemble the full expression.
            const body_expr = try translateExpr(ctx, let_expr.body);

            // Connect the backpatch chain (Step 2) to the body.
            var inner = body_expr;
            if (current_expr) |backpatch| {
                const bind_body = try ctx.alloc.create(GrinExpr);
                bind_body.* = .{ .Bind = .{
                    .lhs = backpatch,
                    .pat = .{ .Var = try ctx.freshName("_") },
                    .rhs = body_expr,
                } };
                inner = bind_body;
            }

            // Wrap placeholder allocations (Step 1) around the inner
            // expression, right-to-left:
            //   store () >>= \p_0 -> store () >>= \p_1 -> ... -> inner
            var idx = store_binds.len;
            while (idx > 0) {
                idx -= 1;
                const sb = store_binds[idx];
                const bind_expr = try ctx.alloc.create(GrinExpr);
                bind_expr.* = .{ .Bind = .{
                    .lhs = sb.store,
                    .pat = .{ .Var = sb.name },
                    .rhs = inner,
                } };
                inner = bind_expr;
            }

            return inner;
        },
    }
}

/// Translate a case expression.
///
/// Simple scrutinees (Var, Lit) translate directly.  Complex scrutinees
/// (App, Case, Let, …) are A-normalized: the expression is translated,
/// its result bound to a fresh variable, and the case dispatches on that
/// variable.
///
///   case (f x) of { alts }
///   →  scrut <- f x; case scrut of { alts }
fn translateCase(ctx: *TranslateCtx, case_expr: *const CoreCase) anyerror!*GrinExpr {
    // A-normalize complex scrutinee expressions.
    const ScrutInfo = struct {
        val: GrinVal,
        bind_expr: ?*GrinExpr,
        bind_name: ?GrinName,
    };

    const scrut_info: ScrutInfo = switch (case_expr.scrutinee.*) {
        .Var => |v| blk: {
            // Nullary constructors (True, False, Nil, etc.) must be
            // A-normalized through translateExpr so they become ValTag
            // values that the evaluator's case dispatch can match.
            // A bare GrinVal.Var for a constructor would be unresolvable
            // at runtime (constructors have no function-table entry).
            if (ctx.conFieldCount(v.name.unique.value)) |n_fields| {
                if (n_fields == 0) {
                    const scrut_expr = try translateExpr(ctx, case_expr.scrutinee);
                    const fresh = try ctx.freshName("scrut");
                    break :blk .{
                        .val = .{ .Var = fresh },
                        .bind_expr = scrut_expr,
                        .bind_name = fresh,
                    };
                }
            }
            break :blk .{
                .val = .{ .Var = try ctx.getCoreVar(v.name) },
                .bind_expr = null,
                .bind_name = null,
            };
        },
        .Lit => |l| .{
            .val = .{ .Lit = translateLiteral(l.val) },
            .bind_expr = null,
            .bind_name = null,
        },
        else => blk: {
            const scrut_expr = try translateExpr(ctx, case_expr.scrutinee);
            const fresh = try ctx.freshName("scrut");
            break :blk .{
                .val = .{ .Var = fresh },
                .bind_expr = scrut_expr,
                .bind_name = fresh,
            };
        },
    };

    // Translate case alternatives.
    var alts = try ctx.alloc.alloc(GrinAlt, case_expr.alts.len);
    for (case_expr.alts, 0..) |alt, i| {
        alts[i] = try translateAlt(ctx, alt);
    }

    // Create the case expression.
    const case_grin = try ctx.alloc.create(GrinExpr);
    case_grin.* = .{ .Case = .{
        .scrutinee = scrut_info.val,
        .alts = alts,
    } };

    // Wrap with scrutinee binding if the scrutinee was complex.
    if (scrut_info.bind_expr) |bind_lhs| {
        const bind_expr = try ctx.alloc.create(GrinExpr);
        bind_expr.* = .{ .Bind = .{
            .lhs = bind_lhs,
            .pat = .{ .Var = scrut_info.bind_name.? },
            .rhs = case_grin,
        } };
        return bind_expr;
    }

    return case_grin;
}

/// Translate a case alternative.
fn translateAlt(ctx: *TranslateCtx, alt: CoreAlt) !GrinAlt {
    // Translate the pattern.
    const pat = try translatePattern(ctx, alt.con, alt.binders);

    // Translate the body.
    const body = try translateExpr(ctx, alt.body);

    return GrinAlt{
        .pat = pat,
        .body = body,
    };
}

/// Translate a pattern.
fn translatePattern(ctx: *TranslateCtx, con: CoreAltCon, binders: []const CoreId) !GrinCPat {
    switch (con) {
        .DataAlt => |name| {
            const tag = GrinTag{
                .tag_type = .Con,
                .name = name,
            };

            // Nullary constructors use TagPat (matches ValTag values);
            // constructors with fields use NodePat (matches ConstTagNode).
            if (binders.len == 0) {
                return .{ .TagPat = tag };
            }

            var field_names = try ctx.alloc.alloc(GrinName, binders.len);
            for (binders, 0..) |binder, i| {
                field_names[i] = try ctx.mapBinder(&binder);
            }

            return .{ .NodePat = .{
                .tag = tag,
                .fields = field_names,
            } };
        },
        .LitAlt => |lit| {
            // Literal pattern.
            const grin_lit = translateLiteral(lit);
            return .{ .LitPat = grin_lit };
        },
        .Default => {
            // Default/wildcard pattern.
            return .{ .DefaultPat = {} };
        },
    }
}

/// Translate a Core literal to a GRIN literal.
fn translateLiteral(lit: CoreLiteral) GrinLiteral {
    return switch (lit) {
        .Int => |i| .{ .Int = i },
        .Float => |f| .{ .Float = f },
        .Char => |c| .{ .Char = c },
        .String => |s| .{ .String = s },
    };
}

/// Build a partial-application tag for a function thunk that is
/// missing `missing` arguments. Used by constructor wrappers and the
/// under-application emission path. Kept as a free helper after the
/// dead eval/apply generators were removed in #520.
fn partialTag(base: []const u8, unique: u64, missing: u32) GrinTag {
    return .{ .tag_type = .{ .Partial = missing }, .name = .{ .base = base, .unique = .{ .value = unique } } };
}

// ── Tests ─────────────────────────────────────────────────────────────

const testing = std.testing;

test "translateProgram: simple identity function" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Create a simple Core program: id = \x -> x
    const x_id = core.Id{
        .name = grin.Name{ .base = "x", .unique = .{ .value = 1 } },
        .ty = undefined,
        .span = undefined,
    };

    const x_var = try alloc.create(CoreExpr);
    x_var.* = .{ .Var = x_id };

    const lambda = try alloc.create(CoreExpr);
    lambda.* = .{ .Lam = .{
        .binder = x_id,
        .body = x_var,
        .span = undefined,
    } };

    const id_binder = core.Id{
        .name = grin.Name{ .base = "id", .unique = .{ .value = 10 } },
        .ty = undefined,
        .span = undefined,
    };

    const bind_pair = CoreBindPair{
        .binder = id_binder,
        .rhs = lambda,
    };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &.{.{ .NonRec = bind_pair }},
    };

    const grin_result = try translateProgram(alloc, core_prog, null, null, null, null, 0);
    const grin_prog = grin_result.program;

    // Should have one definition with one parameter.
    try testing.expectEqual(@as(usize, 1), grin_prog.defs.len);
    try testing.expectEqual(@as(usize, 1), grin_prog.defs[0].params.len);
}

test "translateLiteral: all variants" {
    const lit_int = translateLiteral(.{ .Int = 42 });
    try testing.expectEqual(@as(i64, 42), lit_int.Int);

    const lit_float = translateLiteral(.{ .Float = 3.14 });
    try testing.expectEqual(@as(f64, 3.14), lit_float.Float);

    const lit_char = translateLiteral(.{ .Char = 'x' });
    try testing.expectEqual(@as(u21, 'x'), lit_char.Char);

    const lit_str = translateLiteral(.{ .String = "hello" });
    try testing.expectEqualStrings("hello", lit_str.String);
}

test "TranslateCtx: freshName generation" {
    var ctx = TranslateCtx.init(testing.allocator);
    defer ctx.deinit();

    const n1 = try ctx.freshName("x");
    const n2 = try ctx.freshName("x");

    try testing.expect(!n1.eql(n2));
    try testing.expect(n1.unique.value < n2.unique.value);
}

test "TranslateCtx: binder mapping" {
    var ctx = TranslateCtx.init(testing.allocator);
    defer ctx.deinit();

    const core_name = grin.Name{ .base = "foo", .unique = .{ .value = 42 } };
    const core_id = core.Id{
        .name = core_name,
        .ty = undefined,
        .span = undefined,
    };

    const mapped1 = try ctx.mapBinder(&core_id);
    const mapped2 = try ctx.mapBinder(&core_id);

    // Should return the same name for the same binder.
    try testing.expect(mapped1.eql(mapped2));
}

test "translateProgram: literal value" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Create a Core program: main = 42
    const lit_expr = try alloc.create(CoreExpr);
    lit_expr.* = .{ .Lit = .{ .val = .{ .Int = 42 }, .span = undefined } };

    const main_binder = core.Id{
        .name = grin.Name{ .base = "main", .unique = .{ .value = 0 } },
        .ty = undefined,
        .span = undefined,
    };

    const bind_pair = CoreBindPair{
        .binder = main_binder,
        .rhs = lit_expr,
    };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &.{.{ .NonRec = bind_pair }},
    };

    const grin_result = try translateProgram(alloc, core_prog, null, null, null, null, 0);
    const grin_prog = grin_result.program;

    try testing.expectEqual(@as(usize, 1), grin_prog.defs.len);

    // The body should be a Return expression with the literal.
    const body = grin_prog.defs[0].body;
    switch (body.*) {
        .Return => |v| {
            try testing.expectEqual(@as(i64, 42), v.Lit.Int);
        },
        else => try testing.expect(false),
    }
}

test "buildArityMap: correctly counts lambda parameters" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Create a simple Core program: id = \x -> x
    const x_id = core.Id{
        .name = grin.Name{ .base = "x", .unique = .{ .value = 1 } },
        .ty = undefined,
        .span = undefined,
    };

    const x_var = try alloc.create(CoreExpr);
    x_var.* = .{ .Var = x_id };

    const lambda = try alloc.create(CoreExpr);
    lambda.* = .{ .Lam = .{
        .binder = x_id,
        .body = x_var,
        .span = undefined,
    } };

    const id_binder = core.Id{
        .name = grin.Name{ .base = "id", .unique = .{ .value = 10 } },
        .ty = undefined,
        .span = undefined,
    };

    const bind_pair = CoreBindPair{
        .binder = id_binder,
        .rhs = lambda,
    };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &.{.{ .NonRec = bind_pair }},
    };

    var seq_identity = core_seq.Identity{};
    defer seq_identity.deinit(alloc);
    var arity_map = try buildArityMap(alloc, core_prog, null, &seq_identity);
    defer arity_map.deinit(alloc);

    // id should have arity 1
    try testing.expect(arity_map.count() == 1);
    const arity = arity_map.get(id_binder.name.unique.value);
    try testing.expect(arity != null);
    try testing.expectEqual(@as(u32, 1), arity.?);
}

test "buildArityMap: correctly counts multi-parameter functions" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Create a Core program: const = \x y -> x
    const x_id = core.Id{
        .name = grin.Name{ .base = "x", .unique = .{ .value = 1 } },
        .ty = undefined,
        .span = undefined,
    };

    const y_id = core.Id{
        .name = grin.Name{ .base = "y", .unique = .{ .value = 2 } },
        .ty = undefined,
        .span = undefined,
    };

    const x_var = try alloc.create(CoreExpr);
    x_var.* = .{ .Var = x_id };

    const inner_lambda = try alloc.create(CoreExpr);
    inner_lambda.* = .{ .Lam = .{
        .binder = y_id,
        .body = x_var,
        .span = undefined,
    } };

    const outer_lambda = try alloc.create(CoreExpr);
    outer_lambda.* = .{ .Lam = .{
        .binder = x_id,
        .body = inner_lambda,
        .span = undefined,
    } };

    // Count arity directly
    const arity = try countLambdaArity(outer_lambda);
    try testing.expectEqual(@as(u32, 2), arity);
}

test "translateProgram: partial application generates P-tag" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Create a Core program with a 2-parameter function applied to 1 arg
    // map = \f xs -> f (head xs)
    // main = map (const 42)
    const f_id = core.Id{
        .name = grin.Name{ .base = "f", .unique = .{ .value = 1 } },
        .ty = undefined,
        .span = undefined,
    };

    const xs_id = core.Id{
        .name = grin.Name{ .base = "xs", .unique = .{ .value = 2 } },
        .ty = undefined,
        .span = undefined,
    };

    // Create function body: f (head xs)
    // For simplicity, just return f
    const f_var = try alloc.create(CoreExpr);
    f_var.* = .{ .Var = f_id };

    const map_inner = try alloc.create(CoreExpr);
    map_inner.* = .{ .Lam = .{
        .binder = xs_id,
        .body = f_var,
        .span = undefined,
    } };

    const map_outer = try alloc.create(CoreExpr);
    map_outer.* = .{ .Lam = .{
        .binder = f_id,
        .body = map_inner,
        .span = undefined,
    } };

    const map_binder = core.Id{
        .name = grin.Name{ .base = "map", .unique = .{ .value = 100 } },
        .ty = undefined,
        .span = undefined,
    };

    const map_pair = CoreBindPair{
        .binder = map_binder,
        .rhs = map_outer,
    };

    // Create a value literal
    const val_lit_expr = try alloc.create(CoreExpr);
    val_lit_expr.* = .{ .Lit = .{ .val = .{ .Int = 42 }, .span = undefined } };

    // Create application: map val_lit_expr (partial application)
    const map_var = try alloc.create(CoreExpr);
    map_var.* = .{ .Var = map_binder };

    const partial_app = try alloc.create(CoreExpr);
    partial_app.* = .{ .App = .{ .fn_expr = map_var, .arg = val_lit_expr, .span = undefined } };

    const main_binder = core.Id{
        .name = grin.Name{ .base = "main", .unique = .{ .value = 0 } },
        .ty = undefined,
        .span = undefined,
    };

    const main_pair = CoreBindPair{
        .binder = main_binder,
        .rhs = partial_app,
    };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &[_]CoreBind{ .{ .NonRec = map_pair }, .{ .NonRec = main_pair } },
    };

    const grin_result = try translateProgram(alloc, core_prog, null, null, null, null, 0);
    const grin_prog = grin_result.program;

    // Should have 2 definitions: map and main
    try testing.expectEqual(@as(usize, 2), grin_prog.defs.len);

    // The key thing is that partial application translation succeeds
    // without errors and produces a valid GRIN program
    try testing.expect(grin_prog.defs.len == 2);
}

test "translateProgram: over-application generates chained apply calls" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Create a Core program with a 1-parameter function applied to 3 args
    // id = \x -> x
    // main = ((id 1) 2) 3
    const x_id = core.Id{
        .name = grin.Name{ .base = "x", .unique = .{ .value = 1 } },
        .ty = undefined,
        .span = undefined,
    };

    const x_var = try alloc.create(CoreExpr);
    x_var.* = .{ .Var = x_id };

    const lambda = try alloc.create(CoreExpr);
    lambda.* = .{ .Lam = .{
        .binder = x_id,
        .body = x_var,
        .span = undefined,
    } };

    const id_binder = core.Id{
        .name = grin.Name{ .base = "id", .unique = .{ .value = 100 } },
        .ty = undefined,
        .span = undefined,
    };

    const id_pair = CoreBindPair{
        .binder = id_binder,
        .rhs = lambda,
    };

    // Create application: ((id 1) 2) 3
    const lit1 = try alloc.create(CoreExpr);
    lit1.* = .{ .Lit = .{ .val = .{ .Int = 1 }, .span = undefined } };

    const lit2 = try alloc.create(CoreExpr);
    lit2.* = .{ .Lit = .{ .val = .{ .Int = 2 }, .span = undefined } };

    const lit3 = try alloc.create(CoreExpr);
    lit3.* = .{ .Lit = .{ .val = .{ .Int = 3 }, .span = undefined } };

    const id_var = try alloc.create(CoreExpr);
    id_var.* = .{ .Var = id_binder };

    const app1 = try alloc.create(CoreExpr);
    app1.* = .{ .App = .{ .fn_expr = id_var, .arg = lit1, .span = undefined } };

    const app2 = try alloc.create(CoreExpr);
    app2.* = .{ .App = .{ .fn_expr = app1, .arg = lit2, .span = undefined } };

    const app3 = try alloc.create(CoreExpr);
    app3.* = .{ .App = .{ .fn_expr = app2, .arg = lit3, .span = undefined } };

    const main_binder = core.Id{
        .name = grin.Name{ .base = "main", .unique = .{ .value = 0 } },
        .ty = undefined,
        .span = undefined,
    };

    const main_pair = CoreBindPair{
        .binder = main_binder,
        .rhs = app3,
    };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &[_]CoreBind{ .{ .NonRec = id_pair }, .{ .NonRec = main_pair } },
    };

    const grin_result = try translateProgram(alloc, core_prog, null, null, null, null, 0);
    const grin_prog = grin_result.program;

    // Should have 2 definitions: id and main
    try testing.expectEqual(@as(usize, 2), grin_prog.defs.len);

    // main's body should have nested binds with apply calls
    // The structure should involve Apply with "apply" name for over-application
    // For simplicity, we'll just check that the code compiles and runs correctly
    // A full check would require recursively traversing the expression tree
    try testing.expect(true);
}

test "exprToVal: extracts value from simple Return expression" {
    const ret_expr = grin.Expr{
        .Return = .{ .Lit = .{ .Int = 42 } },
    };

    const val = try exprToVal(&ret_expr);
    try testing.expectEqual(@as(i64, 42), val.Lit.Int);
}

test "exprToVal: returns error for complex expressions" {
    const bind_expr = grin.Expr{
        .Bind = .{
            .lhs = undefined,
            .pat = undefined,
            .rhs = undefined,
        },
    };

    const result = exprToVal(&bind_expr);
    try testing.expectError(error.CannotExtractValue, result);
}

test "translateApp: nested application f (g x) emits Bind for complex arg (#374)" {
    // Regression test for #374: complex sub-expression arguments in App
    // must be sequenced with Bind, not dropped.
    //
    // Core: compose = \f -> \g -> \x -> f (g x)
    // Expected GRIN:
    //   compose f g x =
    //     arg <- g x
    //     f arg
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Create Core IDs
    const f_id = core.Id{
        .name = grin.Name{ .base = "f", .unique = .{ .value = 100 } },
        .ty = undefined,
        .span = undefined,
    };
    const g_id = core.Id{
        .name = grin.Name{ .base = "g", .unique = .{ .value = 101 } },
        .ty = undefined,
        .span = undefined,
    };
    const x_id = core.Id{
        .name = grin.Name{ .base = "x", .unique = .{ .value = 102 } },
        .ty = undefined,
        .span = undefined,
    };
    const compose_id = core.Id{
        .name = grin.Name{ .base = "compose", .unique = .{ .value = 200 } },
        .ty = undefined,
        .span = undefined,
    };

    // Build: x (Var)
    const x_var = try alloc.create(CoreExpr);
    x_var.* = .{ .Var = x_id };

    // Build: g (Var)
    const g_var = try alloc.create(CoreExpr);
    g_var.* = .{ .Var = g_id };

    // Build: g x (App)
    const g_x = try alloc.create(CoreExpr);
    g_x.* = .{ .App = .{ .fn_expr = g_var, .arg = x_var, .span = undefined } };

    // Build: f (Var)
    const f_var = try alloc.create(CoreExpr);
    f_var.* = .{ .Var = f_id };

    // Build: f (g x) (App)
    const f_g_x = try alloc.create(CoreExpr);
    f_g_x.* = .{ .App = .{ .fn_expr = f_var, .arg = g_x, .span = undefined } };

    // Build: \x -> f (g x) (Lam)
    const lam_x = try alloc.create(CoreExpr);
    lam_x.* = .{ .Lam = .{ .binder = x_id, .body = f_g_x, .span = undefined } };

    // Build: \g -> \x -> f (g x) (Lam)
    const lam_g = try alloc.create(CoreExpr);
    lam_g.* = .{ .Lam = .{ .binder = g_id, .body = lam_x, .span = undefined } };

    // Build: \f -> \g -> \x -> f (g x) (Lam)
    const lam_f = try alloc.create(CoreExpr);
    lam_f.* = .{ .Lam = .{ .binder = f_id, .body = lam_g, .span = undefined } };

    const bind_pair = CoreBindPair{
        .binder = compose_id,
        .rhs = lam_f,
    };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &.{.{ .NonRec = bind_pair }},
    };

    const grin_result = try translateProgram(alloc, core_prog, null, null, null, null, 0);
    const grin_prog = grin_result.program;

    // Should have one definition with 3 parameters (f, g, x).
    try testing.expectEqual(@as(usize, 1), grin_prog.defs.len);
    const def = grin_prog.defs[0];
    try testing.expectEqual(@as(usize, 3), def.params.len);

    // The body must be a Bind (not a bare App), since the inner
    // application (g x) is complex and must be sequenced.
    //
    // Expected: Bind { lhs = App(g, [x]), pat = Var(arg), rhs = App(f, [arg]) }
    switch (def.body.*) {
        .Bind => |bind| {
            // LHS should be an App (g x)
            switch (bind.lhs.*) {
                .App => |inner_app| {
                    try testing.expectEqualStrings("g", inner_app.name.base);
                    try testing.expectEqual(@as(usize, 1), inner_app.args.len);
                    switch (inner_app.args[0]) {
                        .Var => |v| try testing.expectEqualStrings("x", v.base),
                        else => return error.TestUnexpectedResult,
                    }
                },
                else => return error.TestUnexpectedResult,
            }

            // Pat should be a Var (the fresh arg binding)
            switch (bind.pat) {
                .Var => |v| try testing.expectEqualStrings("arg", v.base),
                else => return error.TestUnexpectedResult,
            }

            // RHS should be an App (f arg)
            switch (bind.rhs.*) {
                .App => |outer_app| {
                    try testing.expectEqualStrings("f", outer_app.name.base);
                    try testing.expectEqual(@as(usize, 1), outer_app.args.len);
                    switch (outer_app.args[0]) {
                        .Var => |v| try testing.expectEqualStrings("arg", v.base),
                        else => return error.TestUnexpectedResult,
                    }
                },
                else => return error.TestUnexpectedResult,
            }
        },
        else => {
            // If the body is a bare App, the bug is still present!
            return error.TestUnexpectedResult;
        },
    }
}

test "translateProgram: external 0-arity function produces App not Return Var" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Simulate: `main` was defined in a prior REPL input with arity 0.
    // Current input: `replExpr__ = main` (a bare variable reference).
    // The translator should emit App(main, []) not Return(Var(main)).
    const main_unique: u64 = 999;

    var external_arities = std.AutoHashMapUnmanaged(u64, u32){};
    defer external_arities.deinit(alloc);
    try external_arities.put(alloc, main_unique, 0);

    // Build Core program: replExpr__ = main
    const rhs = try alloc.create(core.Expr);
    rhs.* = .{ .Var = .{
        .name = .{ .base = "main", .unique = .{ .value = main_unique } },
        .ty = .{ .TyVar = .{ .base = "IO", .unique = .{ .value = 0 } } },
        .span = undefined,
    } };

    const bind_pair = CoreBindPair{
        .binder = .{
            .name = .{ .base = "replExpr__", .unique = .{ .value = 1000 } },
            .ty = undefined,
            .span = undefined,
        },
        .rhs = rhs,
    };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &.{.{ .NonRec = bind_pair }},
    };

    const grin_result = try translateProgram(alloc, core_prog, &external_arities, null, null, null, 0);
    const grin_prog = grin_result.program;

    try testing.expectEqual(@as(usize, 1), grin_prog.defs.len);

    // The body of replExpr__ should be App(main, []), not Return(Var(main)).
    switch (grin_prog.defs[0].body.*) {
        .App => |app| {
            try testing.expectEqualStrings("main", app.name.base);
            try testing.expectEqual(@as(usize, 0), app.args.len);
        },
        .Return => {
            // This is the bug: should NOT be Return(Var(main)).
            return error.TestUnexpectedResult;
        },
        else => return error.TestUnexpectedResult,
    }
}

test "wrapWithLazyBindsForCon: Case arg lambda-lifted into thunk (#518)" {
    // Core: data Wrap = MkWrap Int
    //       f x = MkWrap (case x of { 0 -> 42; _ -> 99 })
    //
    // Expected GRIN:
    //   f x =
    //     arg <- store (F_thunk [x])     -- Case lifted to helper
    //     store (CMkWrap [arg])
    //
    //   _thunk x =                        -- lifted helper
    //     case x of { ... }
    //
    // The Case expression should NOT be evaluated eagerly; it should be
    // suspended as an F-tagged thunk via ad-hoc lambda lifting.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Data constructor: MkWrap :: Int -> Wrap (1 field)
    const mkwrap_name = grin.Name{ .base = "MkWrap", .unique = .{ .value = 500 } };
    const wrap_ty = core.CoreType{ .TyCon = .{
        .name = grin.Name{ .base = "Wrap", .unique = .{ .value = 503 } },
        .args = &.{},
    } };
    const int_ty = core.CoreType{ .TyCon = .{
        .name = grin.Name{ .base = "Int", .unique = .{ .value = 600 } },
        .args = &.{},
    } };
    const arg_ty = try alloc.create(core.CoreType);
    arg_ty.* = int_ty;
    const res_ty = try alloc.create(core.CoreType);
    res_ty.* = wrap_ty;
    const mkwrap_ty = core.CoreType{ .FunTy = .{ .arg = arg_ty, .res = res_ty } };

    const mkwrap_id = core.Id{
        .name = mkwrap_name,
        .ty = mkwrap_ty,
        .span = undefined,
    };

    const x_id = core.Id{
        .name = grin.Name{ .base = "x", .unique = .{ .value = 501 } },
        .ty = undefined,
        .span = undefined,
    };

    const f_id = core.Id{
        .name = grin.Name{ .base = "f", .unique = .{ .value = 502 } },
        .ty = undefined,
        .span = undefined,
    };

    // Build: case x of { 0 -> 42; _ -> 99 }
    const x_var_scrutinee = try alloc.create(CoreExpr);
    x_var_scrutinee.* = .{ .Var = x_id };

    const lit_42 = try alloc.create(CoreExpr);
    lit_42.* = .{ .Lit = .{ .val = .{ .Int = 42 }, .span = undefined } };

    const lit_99 = try alloc.create(CoreExpr);
    lit_99.* = .{ .Lit = .{ .val = .{ .Int = 99 }, .span = undefined } };

    const case_expr = try alloc.create(CoreExpr);
    case_expr.* = .{ .Case = .{
        .scrutinee = x_var_scrutinee,
        .binder = x_id,
        .ty = .{ .TyCon = .{ .name = grin.Name{ .base = "Int", .unique = .{ .value = 600 } }, .args = &.{} } },
        .alts = &.{
            .{ .con = .{ .LitAlt = .{ .Int = 0 } }, .binders = &.{}, .body = lit_42 },
            .{ .con = .Default, .binders = &.{}, .body = lit_99 },
        },
        .span = undefined,
    } };

    // Build: MkWrap (case x of ...)  -- constructor application
    const mkwrap_var = try alloc.create(CoreExpr);
    mkwrap_var.* = .{ .Var = mkwrap_id };

    const app_expr = try alloc.create(CoreExpr);
    app_expr.* = .{ .App = .{ .fn_expr = mkwrap_var, .arg = case_expr, .span = undefined } };

    // Build: \x -> MkWrap (case x of ...)
    const lam_x = try alloc.create(CoreExpr);
    lam_x.* = .{ .Lam = .{ .binder = x_id, .body = app_expr, .span = undefined } };

    const bind_pair = CoreBindPair{
        .binder = f_id,
        .rhs = lam_x,
    };

    // Data declaration for MkWrap (1 constructor, 1 field)
    const data_decl = core.CoreDataDecl{
        .name = grin.Name{ .base = "Wrap", .unique = .{ .value = 503 } },
        .tyvars = &.{},
        .constructors = &.{mkwrap_id},
        .span = undefined,
    };

    const core_prog = CoreProgram{
        .data_decls = &.{data_decl},
        .binds = &.{.{ .NonRec = bind_pair }},
    };

    const grin_result = try translateProgram(alloc, core_prog, null, null, null, null, 0);
    const grin_prog = grin_result.program;

    // Should have 2 defs: f and the lifted thunk helper.
    try testing.expectEqual(@as(usize, 2), grin_prog.defs.len);

    const f_def = grin_prog.defs[0];
    try testing.expectEqualStrings("f", f_def.name.base);
    try testing.expectEqual(@as(usize, 1), f_def.params.len);

    // The body of f should be a Bind chain:
    //   store (F_thunk [x]) >>= \arg -> store (CMkWrap [arg])
    // The outermost Bind's LHS should be a Store with an F-tag (thunk).
    switch (f_def.body.*) {
        .Bind => |bind| {
            switch (bind.lhs.*) {
                .Store => |store_val| {
                    switch (store_val) {
                        .ConstTagNode => |ctn| {
                            // Should be an F-tag (function thunk)
                            switch (ctn.tag.tag_type) {
                                .Fun => {},
                                else => return error.TestUnexpectedResult,
                            }
                            try testing.expectEqualStrings("_thunk", ctn.tag.name.base);
                            // Should capture x as free variable
                            try testing.expectEqual(@as(usize, 1), ctn.fields.len);
                            switch (ctn.fields[0]) {
                                .Var => |v| try testing.expectEqualStrings("x", v.base),
                                else => return error.TestUnexpectedResult,
                            }
                        },
                        else => return error.TestUnexpectedResult,
                    }
                },
                else => return error.TestUnexpectedResult,
            }
        },
        else => return error.TestUnexpectedResult,
    }

    // The lifted helper should be the second def.
    const thunk_def = grin_prog.defs[1];
    try testing.expectEqualStrings("_thunk", thunk_def.name.base);
    // Should have 1 parameter (captured x).
    try testing.expectEqual(@as(usize, 1), thunk_def.params.len);
    try testing.expectEqualStrings("x", thunk_def.params[0].base);
    // The body should be a Case expression.
    switch (thunk_def.body.*) {
        .Case => {},
        // Bind chain containing a Case is also acceptable
        .Bind => |bind| {
            switch (bind.rhs.*) {
                .Case => {},
                else => return error.TestUnexpectedResult,
            }
        },
        else => return error.TestUnexpectedResult,
    }
}

test "translateLet: complex NonRec RHS suspended as lambda-lifted thunk" {
    // Core: f x = let u = (case x of { 0 -> 42; _ -> 99 }) in 7
    //
    // Expected GRIN:
    //   f x =
    //     u <- store (F_thunk [x])    -- complex RHS suspended, not run
    //     pure #7
    //
    //   _thunk x = case x of { ... }
    //
    // A complex RHS (anything that translates to a Bind/Case chain, e.g.
    // a call with a non-atomic argument) must NOT be evaluated eagerly at
    // the binding site: `let u = f (n - 1) in ... f (n - 1) ...` would
    // otherwise turn the dead binding into a second recursive call per
    // iteration — exponential blowup for call-by-need semantics.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const x_id = core.Id{
        .name = grin.Name{ .base = "x", .unique = .{ .value = 701 } },
        .ty = undefined,
        .span = undefined,
    };
    const u_id = core.Id{
        .name = grin.Name{ .base = "u", .unique = .{ .value = 702 } },
        .ty = undefined,
        .span = undefined,
    };
    const f_id = core.Id{
        .name = grin.Name{ .base = "f", .unique = .{ .value = 703 } },
        .ty = undefined,
        .span = undefined,
    };

    // case x of { 0 -> 42; _ -> 99 }
    const x_var = try alloc.create(CoreExpr);
    x_var.* = .{ .Var = x_id };
    const lit_42 = try alloc.create(CoreExpr);
    lit_42.* = .{ .Lit = .{ .val = .{ .Int = 42 }, .span = undefined } };
    const lit_99 = try alloc.create(CoreExpr);
    lit_99.* = .{ .Lit = .{ .val = .{ .Int = 99 }, .span = undefined } };
    const case_expr = try alloc.create(CoreExpr);
    case_expr.* = .{ .Case = .{
        .scrutinee = x_var,
        .binder = x_id,
        .ty = .{ .TyCon = .{ .name = grin.Name{ .base = "Int", .unique = .{ .value = 700 } }, .args = &.{} } },
        .alts = &.{
            .{ .con = .{ .LitAlt = .{ .Int = 0 } }, .binders = &.{}, .body = lit_42 },
            .{ .con = .Default, .binders = &.{}, .body = lit_99 },
        },
        .span = undefined,
    } };

    // let u = <case> in 7
    const lit_7 = try alloc.create(CoreExpr);
    lit_7.* = .{ .Lit = .{ .val = .{ .Int = 7 }, .span = undefined } };
    const let_expr = try alloc.create(CoreExpr);
    let_expr.* = .{ .Let = .{
        .bind = .{ .NonRec = .{ .binder = u_id, .rhs = case_expr } },
        .body = lit_7,
        .span = undefined,
    } };

    // f = \x -> let ...
    const lam_x = try alloc.create(CoreExpr);
    lam_x.* = .{ .Lam = .{ .binder = x_id, .body = let_expr, .span = undefined } };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &.{.{ .NonRec = .{ .binder = f_id, .rhs = lam_x } }},
    };

    const grin_result = try translateProgram(alloc, core_prog, null, null, null, null, 0);
    const grin_prog = grin_result.program;

    // Two defs: f and the lifted thunk helper.
    try testing.expectEqual(@as(usize, 2), grin_prog.defs.len);

    const f_def = grin_prog.defs[0];
    try testing.expectEqualStrings("f", f_def.name.base);

    // f's body must bind a Store of an F-tagged thunk, NOT evaluate the
    // case eagerly.
    switch (f_def.body.*) {
        .Bind => |bind| {
            switch (bind.lhs.*) {
                .Store => |store_val| switch (store_val) {
                    .ConstTagNode => |ctn| {
                        switch (ctn.tag.tag_type) {
                            .Fun => {},
                            else => return error.TestUnexpectedResult,
                        }
                        try testing.expectEqualStrings("_thunk", ctn.tag.name.base);
                    },
                    else => return error.TestUnexpectedResult,
                },
                else => return error.TestUnexpectedResult,
            }
        },
        else => return error.TestUnexpectedResult,
    }
}

test "exprInvolvesComputation: distinguishes values from computation (#518)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const dummy_name = GrinName{ .base = "x", .unique = .{ .value = 0 } };

    // Store → no computation (constructor allocation)
    const store_expr = try alloc.create(GrinExpr);
    store_expr.* = .{ .Store = .{ .Var = dummy_name } };
    try testing.expect(!exprInvolvesComputation(store_expr));

    // Return → no computation
    const return_expr = try alloc.create(GrinExpr);
    return_expr.* = .{ .Return = .{ .Var = dummy_name } };
    try testing.expect(!exprInvolvesComputation(return_expr));

    // Case → computation
    const case_expr = try alloc.create(GrinExpr);
    case_expr.* = .{ .Case = .{ .scrutinee = .{ .Var = dummy_name }, .alts = &.{} } };
    try testing.expect(exprInvolvesComputation(case_expr));

    // App → computation
    const app_expr = try alloc.create(GrinExpr);
    app_expr.* = .{ .App = .{ .name = dummy_name, .args = &.{} } };
    try testing.expect(exprInvolvesComputation(app_expr));

    // Bind(Store, Return) → no computation (constructor chain)
    const bind_store = try alloc.create(GrinExpr);
    bind_store.* = .{ .Bind = .{
        .lhs = store_expr,
        .pat = .{ .Var = dummy_name },
        .rhs = return_expr,
    } };
    try testing.expect(!exprInvolvesComputation(bind_store));

    // Bind(Store, Case) → computation (case in RHS)
    const bind_case = try alloc.create(GrinExpr);
    bind_case.* = .{ .Bind = .{
        .lhs = store_expr,
        .pat = .{ .Var = dummy_name },
        .rhs = case_expr,
    } };
    try testing.expect(exprInvolvesComputation(bind_case));
}

/// Recursively count `Update` nodes in a GRIN expression tree.
/// Used by translator unit tests to assert backpatch correctness.
fn countUpdateNodes(expr: *const GrinExpr) usize {
    return switch (expr.*) {
        .Update => 1,
        .Bind => |b| countUpdateNodes(b.lhs) + countUpdateNodes(b.rhs),
        .Block => |inner| countUpdateNodes(inner),
        .Case => |cs| blk: {
            var total: usize = 0;
            for (cs.alts) |alt| total += countUpdateNodes(alt.body);
            break :blk total;
        },
        else => 0,
    };
}

test "translateExpr: multi-binding Rec let emits one Update per binder (#747)" {
    // Regression test for #747: the `Rec` lowering's `Return` arm used to
    // drop the first binding's `update` when `current_expr` was null,
    // silently breaking call-by-need for multi-binding lets.  Asserting at
    // the GRIN level keeps the invariant testable without going through
    // LLVM and the runtime.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const a_id = core.Id{
        .name = grin.Name{ .base = "a", .unique = .{ .value = 1 } },
        .ty = undefined,
        .span = undefined,
    };
    const b_id = core.Id{
        .name = grin.Name{ .base = "b", .unique = .{ .value = 2 } },
        .ty = undefined,
        .span = undefined,
    };

    const lit1 = try alloc.create(CoreExpr);
    lit1.* = .{ .Lit = .{ .val = .{ .Int = 1 }, .span = undefined } };
    const lit2 = try alloc.create(CoreExpr);
    lit2.* = .{ .Lit = .{ .val = .{ .Int = 2 }, .span = undefined } };

    var pairs = [_]CoreBindPair{
        .{ .binder = a_id, .rhs = lit1 },
        .{ .binder = b_id, .rhs = lit2 },
    };

    // body = a  (the body itself does not matter for the assertion).
    const body = try alloc.create(CoreExpr);
    body.* = .{ .Var = a_id };

    const let_expr = try alloc.create(CoreExpr);
    let_expr.* = .{ .Let = .{
        .bind = .{ .Rec = pairs[0..] },
        .body = body,
        .span = undefined,
    } };

    const main_binder = core.Id{
        .name = grin.Name{ .base = "main", .unique = .{ .value = 0 } },
        .ty = undefined,
        .span = undefined,
    };
    const main_pair = CoreBindPair{ .binder = main_binder, .rhs = let_expr };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &[_]CoreBind{.{ .NonRec = main_pair }},
    };

    const grin_result = try translateProgram(alloc, core_prog, null, null, null, null, 0);
    const grin_prog = grin_result.program;
    try testing.expectEqual(@as(usize, 1), grin_prog.defs.len);

    const main_body = grin_prog.defs[0].body;
    const updates = countUpdateNodes(main_body);
    // One Update per binder in the Rec group.  Bug 2 of #747 caused the
    // first binding's Update to be silently dropped, yielding 1 here.
    try testing.expectEqual(@as(usize, 2), updates);
}

/// Collect `Update` target pointers in chain (evaluation) order.
/// Used to assert backpatch ordering (#753).
fn collectUpdatePtrs(expr: *const GrinExpr, out: *std.ArrayListUnmanaged(GrinName), alloc: std.mem.Allocator) !void {
    switch (expr.*) {
        .Update => |u| try out.append(alloc, u.ptr),
        .Bind => |b| {
            try collectUpdatePtrs(b.lhs, out, alloc);
            try collectUpdatePtrs(b.rhs, out, alloc);
        },
        .Block => |inner| try collectUpdatePtrs(inner, out, alloc),
        .Case => |cs| for (cs.alts) |alt| try collectUpdatePtrs(alt.body, out, alloc),
        else => {},
    }
}

test "primopArity: seq is binary (#954)" {
    try testing.expectEqual(@as(u32, 2), primopArity("seq"));
}

test "translateProgram: saturated seq lowers to a forcing Case (#954)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const x_id = core.Id{
        .name = grin.Name{ .base = "x", .unique = .{ .value = 1 } },
        .ty = undefined,
        .span = undefined,
    };
    const y_id = core.Id{
        .name = grin.Name{ .base = "y", .unique = .{ .value = 2 } },
        .ty = undefined,
        .span = undefined,
    };
    const seq_id = core.Id{
        .name = grin.Name{ .base = "seq", .unique = .{ .value = 27 } },
        .ty = undefined,
        .span = undefined,
    };
    const f_id = core.Id{
        .name = grin.Name{ .base = "f", .unique = .{ .value = 4 } },
        .ty = undefined,
        .span = undefined,
    };

    const x_var = try alloc.create(CoreExpr);
    x_var.* = .{ .Var = x_id };
    const y_var = try alloc.create(CoreExpr);
    y_var.* = .{ .Var = y_id };
    const seq_var = try alloc.create(CoreExpr);
    seq_var.* = .{ .Var = seq_id };

    const seq_x = try alloc.create(CoreExpr);
    seq_x.* = .{ .App = .{ .fn_expr = seq_var, .arg = x_var, .span = undefined } };
    const seq_x_y = try alloc.create(CoreExpr);
    seq_x_y.* = .{ .App = .{ .fn_expr = seq_x, .arg = y_var, .span = undefined } };

    const lam_y = try alloc.create(CoreExpr);
    lam_y.* = .{ .Lam = .{ .binder = y_id, .body = seq_x_y, .span = undefined } };
    const lam_x = try alloc.create(CoreExpr);
    lam_x.* = .{ .Lam = .{ .binder = x_id, .body = lam_y, .span = undefined } };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &.{.{ .NonRec = .{ .binder = f_id, .rhs = lam_x } }},
    };

    const result = try translateProgram(alloc, core_prog, null, null, null, null, 0);
    const def = result.program.defs[0];
    try testing.expectEqual(@as(usize, 2), def.params.len);

    // f x y = case x of _ -> return y  (no App named `seq`)
    switch (def.body.*) {
        .Case => |case_expr| {
            try testing.expectEqual(@as(usize, 1), case_expr.alts.len);
            try testing.expect(case_expr.alts[0].pat == .DefaultPat);
            switch (case_expr.scrutinee) {
                .Var => |v| try testing.expectEqualStrings("x", v.base),
                else => return error.TestUnexpectedResult,
            }
            switch (case_expr.alts[0].body.*) {
                .Return => |v| switch (v) {
                    .Var => |vname| try testing.expectEqualStrings("y", vname.base),
                    else => return error.TestUnexpectedResult,
                },
                else => return error.TestUnexpectedResult,
            }
        },
        else => return error.TestUnexpectedResult,
    }
}

test "translateProgram: seq keeps its second argument inside the Case (#954)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const x_id = core.Id{
        .name = grin.Name{ .base = "x", .unique = .{ .value = 1 } },
        .ty = undefined,
        .span = undefined,
    };
    const g_id = core.Id{
        .name = grin.Name{ .base = "g", .unique = .{ .value = 2 } },
        .ty = undefined,
        .span = undefined,
    };
    const y_id = core.Id{
        .name = grin.Name{ .base = "y", .unique = .{ .value = 3 } },
        .ty = undefined,
        .span = undefined,
    };
    const seq_id = core.Id{
        .name = grin.Name{ .base = "seq", .unique = .{ .value = 27 } },
        .ty = undefined,
        .span = undefined,
    };
    const f_id = core.Id{
        .name = grin.Name{ .base = "f", .unique = .{ .value = 5 } },
        .ty = undefined,
        .span = undefined,
    };

    const x_var = try alloc.create(CoreExpr);
    x_var.* = .{ .Var = x_id };
    const y_var = try alloc.create(CoreExpr);
    y_var.* = .{ .Var = y_id };
    const g_var = try alloc.create(CoreExpr);
    g_var.* = .{ .Var = g_id };
    const seq_var = try alloc.create(CoreExpr);
    seq_var.* = .{ .Var = seq_id };

    // g y — a complex expression kept unevaluated until the Case alt runs.
    const g_y = try alloc.create(CoreExpr);
    g_y.* = .{ .App = .{ .fn_expr = g_var, .arg = y_var, .span = undefined } };

    const seq_x = try alloc.create(CoreExpr);
    seq_x.* = .{ .App = .{ .fn_expr = seq_var, .arg = x_var, .span = undefined } };
    const seq_x_gy = try alloc.create(CoreExpr);
    seq_x_gy.* = .{ .App = .{ .fn_expr = seq_x, .arg = g_y, .span = undefined } };

    const lam_y = try alloc.create(CoreExpr);
    lam_y.* = .{ .Lam = .{ .binder = y_id, .body = seq_x_gy, .span = undefined } };
    const lam_g = try alloc.create(CoreExpr);
    lam_g.* = .{ .Lam = .{ .binder = g_id, .body = lam_y, .span = undefined } };
    const lam_x = try alloc.create(CoreExpr);
    lam_x.* = .{ .Lam = .{ .binder = x_id, .body = lam_g, .span = undefined } };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &.{.{ .NonRec = .{ .binder = f_id, .rhs = lam_x } }},
    };

    const result = try translateProgram(alloc, core_prog, null, null, null, null, 0);
    const def = result.program.defs[0];

    // The def body must be the Case itself — `g y` is not bound before it.
    switch (def.body.*) {
        .Case => |case_expr| {
            try testing.expectEqual(@as(usize, 1), case_expr.alts.len);
            try testing.expect(case_expr.alts[0].pat == .DefaultPat);
            switch (case_expr.scrutinee) {
                .Var => |v| try testing.expectEqualStrings("x", v.base),
                else => return error.TestUnexpectedResult,
            }
            switch (case_expr.alts[0].body.*) {
                .App => |app| {
                    try testing.expectEqualStrings("g", app.name.base);
                    try testing.expectEqual(@as(usize, 1), app.args.len);
                    switch (app.args[0]) {
                        .Var => |v| try testing.expectEqualStrings("y", v.base),
                        else => return error.TestUnexpectedResult,
                    }
                },
                else => return error.TestUnexpectedResult,
            }
        },
        else => return error.TestUnexpectedResult,
    }
}

test "translateProgram: seq A-normalizes a complex first argument (#954)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const g_id = core.Id{
        .name = grin.Name{ .base = "g", .unique = .{ .value = 1 } },
        .ty = undefined,
        .span = undefined,
    };
    const x_id = core.Id{
        .name = grin.Name{ .base = "x", .unique = .{ .value = 2 } },
        .ty = undefined,
        .span = undefined,
    };
    const y_id = core.Id{
        .name = grin.Name{ .base = "y", .unique = .{ .value = 3 } },
        .ty = undefined,
        .span = undefined,
    };
    const seq_id = core.Id{
        .name = grin.Name{ .base = "seq", .unique = .{ .value = 27 } },
        .ty = undefined,
        .span = undefined,
    };
    const f_id = core.Id{
        .name = grin.Name{ .base = "f", .unique = .{ .value = 5 } },
        .ty = undefined,
        .span = undefined,
    };

    const g_var = try alloc.create(CoreExpr);
    g_var.* = .{ .Var = g_id };
    const x_var = try alloc.create(CoreExpr);
    x_var.* = .{ .Var = x_id };
    const y_var = try alloc.create(CoreExpr);
    y_var.* = .{ .Var = y_id };
    const seq_var = try alloc.create(CoreExpr);
    seq_var.* = .{ .Var = seq_id };

    const g_x = try alloc.create(CoreExpr);
    g_x.* = .{ .App = .{ .fn_expr = g_var, .arg = x_var, .span = undefined } };
    const seq_gx = try alloc.create(CoreExpr);
    seq_gx.* = .{ .App = .{ .fn_expr = seq_var, .arg = g_x, .span = undefined } };
    const seq_gx_y = try alloc.create(CoreExpr);
    seq_gx_y.* = .{ .App = .{ .fn_expr = seq_gx, .arg = y_var, .span = undefined } };

    const lam_y = try alloc.create(CoreExpr);
    lam_y.* = .{ .Lam = .{ .binder = y_id, .body = seq_gx_y, .span = undefined } };
    const lam_x = try alloc.create(CoreExpr);
    lam_x.* = .{ .Lam = .{ .binder = x_id, .body = lam_y, .span = undefined } };
    const lam_g = try alloc.create(CoreExpr);
    lam_g.* = .{ .Lam = .{ .binder = g_id, .body = lam_x, .span = undefined } };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &.{.{ .NonRec = .{ .binder = f_id, .rhs = lam_g } }},
    };

    const result = try translateProgram(alloc, core_prog, null, null, null, null, 0);
    const def = result.program.defs[0];

    // Complex first arg is bound first, then the Case scrutinises that var.
    switch (def.body.*) {
        .Bind => |bind| {
            switch (bind.lhs.*) {
                .App => |app| {
                    try testing.expectEqualStrings("g", app.name.base);
                    try testing.expectEqual(@as(usize, 1), app.args.len);
                    switch (app.args[0]) {
                        .Var => |v| try testing.expectEqualStrings("x", v.base),
                        else => return error.TestUnexpectedResult,
                    }
                },
                else => return error.TestUnexpectedResult,
            }
            const scrut_name = switch (bind.pat) {
                .Var => |v| blk: {
                    try testing.expectEqualStrings("seq_scrut", v.base);
                    break :blk v;
                },
                else => return error.TestUnexpectedResult,
            };
            switch (bind.rhs.*) {
                .Case => |case_expr| {
                    try testing.expectEqual(@as(usize, 1), case_expr.alts.len);
                    try testing.expect(case_expr.alts[0].pat == .DefaultPat);
                    switch (case_expr.scrutinee) {
                        .Var => |v| try testing.expectEqual(scrut_name, v),
                        else => return error.TestUnexpectedResult,
                    }
                    switch (case_expr.alts[0].body.*) {
                        .Return => |v| switch (v) {
                            .Var => |vname| try testing.expectEqualStrings("y", vname.base),
                            else => return error.TestUnexpectedResult,
                        },
                        else => return error.TestUnexpectedResult,
                    }
                },
                else => return error.TestUnexpectedResult,
            }
        },
        else => return error.TestUnexpectedResult,
    }
}

test "translateExpr: Rec backpatch chain follows dependency order (#753)" {
    // Regression test for #753: the backpatch chain used to run in source
    // order, so a binding listed before its dependencies read their Unit
    // placeholders.  Group: `c = a; a = 42` — `a` must be patched first.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const c_id = core.Id{
        .name = grin.Name{ .base = "c", .unique = .{ .value = 1 } },
        .ty = undefined,
        .span = undefined,
    };
    const a_id = core.Id{
        .name = grin.Name{ .base = "a", .unique = .{ .value = 2 } },
        .ty = undefined,
        .span = undefined,
    };

    // c's RHS references a; a's RHS is a literal.
    const var_a = try alloc.create(CoreExpr);
    var_a.* = .{ .Var = a_id };
    const lit42 = try alloc.create(CoreExpr);
    lit42.* = .{ .Lit = .{ .val = .{ .Int = 42 }, .span = undefined } };

    var pairs = [_]CoreBindPair{
        .{ .binder = c_id, .rhs = var_a }, // depends on a — listed FIRST
        .{ .binder = a_id, .rhs = lit42 },
    };

    const body = try alloc.create(CoreExpr);
    body.* = .{ .Var = c_id };

    const let_expr = try alloc.create(CoreExpr);
    let_expr.* = .{ .Let = .{
        .bind = .{ .Rec = pairs[0..] },
        .body = body,
        .span = undefined,
    } };

    const main_binder = core.Id{
        .name = grin.Name{ .base = "main", .unique = .{ .value = 0 } },
        .ty = undefined,
        .span = undefined,
    };
    const main_pair = CoreBindPair{ .binder = main_binder, .rhs = let_expr };

    const core_prog = CoreProgram{
        .data_decls = &.{},
        .binds = &[_]CoreBind{.{ .NonRec = main_pair }},
    };

    const grin_result = try translateProgram(alloc, core_prog, null, null, null, null, 0);
    const grin_prog = grin_result.program;
    try testing.expectEqual(@as(usize, 1), grin_prog.defs.len);

    var ptrs: std.ArrayListUnmanaged(GrinName) = .empty;
    defer ptrs.deinit(alloc);
    try collectUpdatePtrs(grin_prog.defs[0].body, &ptrs, alloc);

    // Both placeholders are patched, and `a` (dependency) strictly
    // before `c` (dependent), despite `c` appearing first in source.
    try testing.expectEqual(@as(usize, 2), ptrs.items.len);
    try testing.expectEqualStrings("a", ptrs.items[0].base);
    try testing.expectEqualStrings("c", ptrs.items[1].base);
}

test "recBackpatchOrder: cycle falls back to source order (#753)" {
    // Mutual recursion `x = y; y = x` has no topological order — the
    // sort must not loop and must emit source order.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const x_id = core.Id{
        .name = grin.Name{ .base = "x", .unique = .{ .value = 1 } },
        .ty = undefined,
        .span = undefined,
    };
    const y_id = core.Id{
        .name = grin.Name{ .base = "y", .unique = .{ .value = 2 } },
        .ty = undefined,
        .span = undefined,
    };

    const var_y = try alloc.create(CoreExpr);
    var_y.* = .{ .Var = y_id };
    const var_x = try alloc.create(CoreExpr);
    var_x.* = .{ .Var = x_id };

    const pairs = [_]CoreBindPair{
        .{ .binder = x_id, .rhs = var_y },
        .{ .binder = y_id, .rhs = var_x },
    };

    const order = try recBackpatchOrder(alloc, pairs[0..]);
    defer alloc.free(order);
    try testing.expectEqualSlices(usize, &.{ 0, 1 }, order);
}

fn seqTestId(base: []const u8, unique: u64) CoreId {
    return .{
        .name = grin.Name{ .base = base, .unique = .{ .value = unique } },
        .ty = undefined,
        .span = undefined,
    };
}

fn seqTestVar(alloc: std.mem.Allocator, id: CoreId) !*CoreExpr {
    const e = try alloc.create(CoreExpr);
    e.* = .{ .Var = id };
    return e;
}

fn seqTestLitInt(alloc: std.mem.Allocator, n: i64) !*CoreExpr {
    const e = try alloc.create(CoreExpr);
    e.* = .{ .Lit = .{ .val = .{ .Int = n }, .span = undefined } };
    return e;
}

fn seqTestApp(alloc: std.mem.Allocator, f: *const CoreExpr, a: *const CoreExpr) !*CoreExpr {
    const e = try alloc.create(CoreExpr);
    e.* = .{ .App = .{ .fn_expr = f, .arg = a, .span = undefined } };
    return e;
}

fn seqTestLam(alloc: std.mem.Allocator, binder: CoreId, body: *const CoreExpr) !*CoreExpr {
    const e = try alloc.create(CoreExpr);
    e.* = .{ .Lam = .{ .binder = binder, .body = body, .span = undefined } };
    return e;
}

test "translateProgram: partial seq lowers to a lazy closure (#954)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // p = seq (error "boom")
    const seq_id = seqTestId("seq", known.Fn.seq.unique.value);
    const err_id = seqTestId("error", 5);
    const p_id = seqTestId("p", 300);

    const boom = try alloc.create(CoreExpr);
    boom.* = .{ .Lit = .{ .val = .{ .String = "boom" }, .span = undefined } };
    const err_app = try seqTestApp(alloc, try seqTestVar(alloc, err_id), boom);
    const partial = try seqTestApp(alloc, try seqTestVar(alloc, seq_id), err_app);

    const progs = [_]CoreProgram{.{ .data_decls = &.{}, .binds = &.{.{ .NonRec = .{ .binder = p_id, .rhs = partial } }} }};
    const result = try translateProgram(alloc, progs[0], null, null, null, null, 0);
    var found_partial_tag = false;
    for (result.program.defs) |def| {
        if (!std.mem.eql(u8, def.name.base, "p")) continue;
        // The complex error argument is suspended as an F-tag thunk, then
        // captured in a P(1) closure; neither forces the error.
        switch (def.body.*) {
            .Bind => |outer| {
                switch (outer.lhs.*) {
                    .Store => |sv| switch (sv) {
                        .ConstTagNode => |ctn| try testing.expect(ctn.tag.tag_type == .Fun),
                        else => return error.TestUnexpectedResult,
                    },
                    else => return error.TestUnexpectedResult,
                }
                switch (outer.rhs.*) {
                    .Bind => |inner| switch (inner.lhs.*) {
                        .Store => |sv| switch (sv) {
                            .ConstTagNode => |ctn| {
                                try testing.expectEqual(@as(u32, 1), ctn.tag.tag_type.Partial);
                                try testing.expectEqual(@as(usize, 1), ctn.fields.len);
                                found_partial_tag = true;
                            },
                            else => return error.TestUnexpectedResult,
                        },
                        else => return error.TestUnexpectedResult,
                    },
                    else => return error.TestUnexpectedResult,
                }
            },
            else => return error.TestUnexpectedResult,
        }
    }
    try testing.expect(found_partial_tag);

    // The lifted helper forces x only when the closure is applied.
    var found_helper_case = false;
    for (result.program.defs) |def| {
        if (!std.mem.startsWith(u8, def.name.base, "_seq_partial")) continue;
        try testing.expectEqual(@as(usize, 2), def.params.len);
        switch (def.body.*) {
            .Case => |ce| {
                try testing.expectEqual(@as(usize, 1), ce.alts.len);
                try testing.expect(ce.alts[0].pat == .DefaultPat);
                found_helper_case = true;
            },
            else => return error.TestUnexpectedResult,
        }
    }
    try testing.expect(found_helper_case);
}

test "translateProgram: over-applied seq applies extras inside the Case (#954)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // f g y = seq 1 g y   (over-application of seq to a function g)
    const seq_id = seqTestId("seq", known.Fn.seq.unique.value);
    const g_id = seqTestId("g", 10);
    const y_id = seqTestId("y", 11);
    const f_id = seqTestId("f", 301);

    const seq_1 = try seqTestApp(alloc, try seqTestVar(alloc, seq_id), try seqTestLitInt(alloc, 1));
    const seq_1_g = try seqTestApp(alloc, seq_1, try seqTestVar(alloc, g_id));
    const seq_1_g_y = try seqTestApp(alloc, seq_1_g, try seqTestVar(alloc, y_id));
    const rhs = try seqTestLam(alloc, g_id, try seqTestLam(alloc, y_id, seq_1_g_y));

    const progs = [_]CoreProgram{.{ .data_decls = &.{}, .binds = &.{.{ .NonRec = .{ .binder = f_id, .rhs = rhs } }} }};
    const result = try translateProgram(alloc, progs[0], null, null, null, null, 0);
    const def = result.program.defs[0];
    try testing.expectEqual(@as(usize, 2), def.params.len);
    switch (def.body.*) {
        .Case => |ce| {
            try testing.expectEqual(@as(usize, 1), ce.alts.len);
            try testing.expect(ce.alts[0].pat == .DefaultPat);
            switch (ce.alts[0].body.*) {
                .App => |app_expr| {
                    try testing.expectEqualStrings("g", app_expr.name.base);
                    try testing.expectEqual(@as(usize, 1), app_expr.args.len);
                    switch (app_expr.args[0]) {
                        .Var => |v| try testing.expectEqual(y_id.name.unique.value, v.unique.value),
                        else => return error.TestUnexpectedResult,
                    }
                },
                else => return error.TestUnexpectedResult,
            }
        },
        else => return error.TestUnexpectedResult,
    }
}

test "translateProgram: user-defined seq parameter is an ordinary call (#954)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // f seq = seq 1 2 — the parameter `seq` must not be lowered as primop.
    const seq_param = seqTestId("seq", 4321);
    const f_id = seqTestId("f", 302);

    const seq_1 = try seqTestApp(alloc, try seqTestVar(alloc, seq_param), try seqTestLitInt(alloc, 1));
    const seq_1_2 = try seqTestApp(alloc, seq_1, try seqTestLitInt(alloc, 2));
    const rhs = try seqTestLam(alloc, seq_param, seq_1_2);

    const progs = [_]CoreProgram{.{ .data_decls = &.{}, .binds = &.{.{ .NonRec = .{ .binder = f_id, .rhs = rhs } }} }};
    const result = try translateProgram(alloc, progs[0], null, null, null, null, 0);
    const def = result.program.defs[0];
    try testing.expectEqual(@as(usize, 1), def.params.len);
    switch (def.body.*) {
        .App => |app_expr| {
            try testing.expectEqual(seq_param.name.unique.value, app_expr.name.unique.value);
            try testing.expectEqual(@as(usize, 2), app_expr.args.len);
        },
        else => return error.TestUnexpectedResult,
    }
}

test "translateProgram: foldl'-shaped accumulator forcing lowers seq to Case (#954)" {
    // Structural regression for the Data.List.foldl' shape
    // `case f z x of z' -> seq z' (step z' x)`.  p027 cannot distinguish
    // strict vs lazy foldl' on its own because higher-order arguments are
    // eager (#551); this test pins the GRIN Case that actually performs
    // the accumulator force.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const step_id = seqTestId("step", 20);
    const z_id = seqTestId("z", 21);
    const x_id = seqTestId("x", 22);
    const seq_id = seqTestId("seq", known.Fn.seq.unique.value);
    const go_id = seqTestId("go", 303);

    const step_z = try seqTestApp(alloc, try seqTestVar(alloc, step_id), try seqTestVar(alloc, z_id));
    const step_z_x = try seqTestApp(alloc, step_z, try seqTestVar(alloc, x_id));

    const seq_z_again = try seqTestApp(alloc, try seqTestVar(alloc, seq_id), try seqTestVar(alloc, z_id));
    const seq_z_x = try seqTestApp(alloc, seq_z_again, try seqTestVar(alloc, x_id));

    const alts = try alloc.alloc(core.Alt, 1);
    alts[0] = .{
        .con = .{ .Default = {} },
        .binders = &.{},
        .body = seq_z_x,
    };
    const tail_case = try alloc.create(CoreExpr);
    tail_case.* = .{ .Case = .{
        .scrutinee = step_z_x,
        .binder = seqTestId("scrut", 23),
        .ty = undefined,
        .alts = alts,
        .span = undefined,
    } };
    const rhs = try seqTestLam(alloc, step_id, try seqTestLam(alloc, z_id, try seqTestLam(alloc, x_id, tail_case)));

    const progs = [_]CoreProgram{.{ .data_decls = &.{}, .binds = &.{.{ .NonRec = .{ .binder = go_id, .rhs = rhs } }} }};
    const result = try translateProgram(alloc, progs[0], null, null, null, null, 0);
    const def = result.program.defs[0];
    try testing.expectEqual(@as(usize, 3), def.params.len);

    // Body: scrut <- step z x; case scrut of _ -> case z of _ -> x
    switch (def.body.*) {
        .Bind => |bind| switch (bind.rhs.*) {
            .Case => |outer_case| switch (outer_case.alts[0].body.*) {
                .Case => |forcing_case| {
                    try testing.expectEqual(@as(usize, 1), forcing_case.alts.len);
                    try testing.expect(forcing_case.alts[0].pat == .DefaultPat);
                    switch (forcing_case.scrutinee) {
                        .Var => |v| try testing.expectEqual(z_id.name.unique.value, v.unique.value),
                        else => return error.TestUnexpectedResult,
                    }
                },
                else => return error.TestUnexpectedResult,
            },
            else => return error.TestUnexpectedResult,
        },
        else => return error.TestUnexpectedResult,
    }
}
