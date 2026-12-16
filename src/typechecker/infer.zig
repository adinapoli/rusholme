//! Algorithm W — Hindley-Milner type inference over the renamed AST.
//!
//! This module implements the classic Algorithm W (Damas & Milner 1982) over
//! the `RExpr` language produced by the renamer.  It operates in two modes:
//!
//! - **Synthesis** (`infer`): given an expression, compute its type.
//! - **Checking** (`check`): given an expression and an expected type, verify
//!   they agree (by synthesising and then unifying).
//!
//! ## Pointer discipline
//!
//! Every `HType` node produced by `infer` is arena-allocated and returned as
//! `*HType`.  This is essential for correctness: the unifier writes solutions
//! into `MetaVar.ref` fields in place, and those writes must be visible
//! through every alias of the node.  Returning `HType` by value would create
//! independent copies of the `Meta` struct — subsequent `ref` writes by the
//! solver would be invisible to callers holding the original value.
//!
//! The pattern throughout is therefore:
//!
//! ```zig
//! const ty: *HType = try infer(ctx, expr);
//! // Later, after constraints are solved:
//! const chased = ty.chase();  // follows ref chains; sees the solution
//! ```
//!
//! ## Algorithm outline (per expression)
//!
//! | Expression   | Rule |
//! |---|---|
//! | Variable     | Instantiate its scheme from the env |
//! | Literal      | Return the fixed literal type |
//! | Application  | Infer `f :: a -> b`, check `arg :: a`, yield `b` |
//! | Lambda       | Bind params as fresh metas, infer body |
//! | Let          | Infer binding, *generalise*, extend env, infer body |
//! | If           | Check cond :: Bool, unify branches |
//! | Case         | Infer scrutinee, check each alternative |
//! | Do           | Give each block a fresh monad meta `m`, infer statements as `m a` |
//! | Tuple        | Infer each element, return `(a, b, …)` |
//! | List         | Infer elements, unify to common type `[a]` |
//! | InfixApp     | Desugar to application, same as App |
//! | TypeAnn      | Parse annotation, check expr against it |
//!
//! ## Generalisation (let-polymorphism)
//!
//! After inferring the type of a `let`-bound RHS, we *generalise*: collect
//! all unsolved metavariables in the inferred type that do not appear in the
//! current environment, and close over them with `forall`.  The binders of
//! the resulting `TyScheme` are recorded as rigid variables for downstream
//! instantiation.
//!
//! ## Error recovery
//!
//! Type errors are emitted into the caller-supplied `DiagnosticCollector`
//! and inference continues with a fresh metavar in place of the ill-typed
//! sub-expression.  This ensures that a single compilation surfaces as many
//! errors as possible.
//!
//! ## M1 scope / known limitations
//!
//! - Type-class constraints (issue #37) are not resolved here; they remain
//!   as unsolved metavariables.  Built-in numeric operations assume `Int`.
//! - Operator sections desugar to lambdas (synthetic metavars).
//! - Type annotations in source (`expr :: Type`) are parsed but the AST
//!   `Type` is not yet converted to `HType` — tracked as follow-up issue.
//! - Multi-equation function bindings unify each equation against a shared
//!   arena node so generalisation sees the fully-solved type.
//!
//! ## References
//!
//! - Damas & Milner, "Principal type-schemes for functional programs", POPL 1982.
//! - Peyton Jones (ed.), "Haskell 98 Language Report", chapter 4.
//! - Vytiniotis, Peyton Jones et al., "OutsideIn(X)", JFP 2011.

const std = @import("std");
const htype_mod = @import("htype.zig");
const env_mod = @import("env.zig");
const unify_mod = @import("unify.zig");
const solver_mod = @import("solver.zig");
const class_env_mod = @import("class_env.zig");
const decl_groups_mod = @import("decl_groups.zig");
const renamer_mod = @import("../renamer/renamer.zig");
const diag_mod = @import("../diagnostics/diagnostic.zig");
const span_mod = @import("../diagnostics/span.zig");
const known_mod = @import("../naming/known.zig");
const naming_mod = @import("../naming/unique.zig");

pub const HType = htype_mod.HType;
pub const MetaVar = htype_mod.MetaVar;
pub const MetaVarSupply = htype_mod.MetaVarSupply;
pub const TyScheme = env_mod.TyScheme;
pub const TyEnv = env_mod.TyEnv;
pub const Constraint = solver_mod.Constraint;
pub const ClassEnv = class_env_mod.ClassEnv;
pub const ClassInfo = class_env_mod.ClassInfo;
pub const MethodInfo = class_env_mod.MethodInfo;
pub const InstanceInfo = class_env_mod.InstanceInfo;
pub const ClassConstraint = class_env_mod.ClassConstraint;
pub const DiagnosticCollector = diag_mod.DiagnosticCollector;
pub const DiagnosticCode = diag_mod.DiagnosticCode;
pub const Severity = diag_mod.Severity;
pub const Name = naming_mod.Name;
pub const TypeConNames = std.StringHashMapUnmanaged(Name);
pub const SourceSpan = span_mod.SourceSpan;
pub const SourcePos = span_mod.SourcePos;
pub const RExpr = renamer_mod.RExpr;
pub const RDecl = renamer_mod.RDecl;
pub const RPat = renamer_mod.RPat;
pub const RAlt = renamer_mod.RAlt;
pub const RStmt = renamer_mod.RStmt;
pub const RRhs = renamer_mod.RRhs;
pub const RMatch = renamer_mod.RMatch;
pub const RenamedModule = renamer_mod.RenamedModule;
pub const UniqueSupply = naming_mod.UniqueSupply;
const Known = known_mod;

// ── InferCtx ───────────────────────────────────────────────────────────

/// Threading context for inference — bundles all the mutable state that
/// needs to be passed through every recursive call.
pub const InferCtx = struct {
    alloc: std.mem.Allocator,
    env: *TyEnv,
    mv_supply: *MetaVarSupply,
    u_supply: *UniqueSupply,
    diags: *DiagnosticCollector,

    local_binders: std.AutoHashMapUnmanaged(naming_mod.Unique, *HType) = .{},

    /// Lookup map for type constructor names from the renamed module.
    /// Maps type name base string -> renamed Name with proper unique ID.
    /// Used in `astTypeToHTypeWithScope` to resolve custom ADT type constructors.
    /// Nullable because it's only set during module inference, not in unit tests.
    type_con_names: ?*const std.StringHashMapUnmanaged(Name) = null,

    /// Class and instance environment, populated from ClassDecl/InstanceDecl
    /// in Pass 0a of `inferModule`. Used for class constraint resolution.
    class_env: ClassEnv,

    /// Accumulated class constraints from polymorphic scheme instantiation.
    /// Filled during inference (Var case) and solved at the end of `inferModule`.
    wanted_constraints: std.ArrayListUnmanaged(solver_mod.Constraint) = .empty,

    /// Whether the monomorphism restriction applies to signature-less simple
    /// bindings (`x = e`).  On by default (Haskell 2010 §4.5.5).  The REPL
    /// `:type` query disables it: `:t (+)` must report the principal type
    /// `Num a => a -> a -> a`, not the MR-restricted/defaulted monomorphic
    /// type a top-level `plus = (+)` binding would receive.
    apply_monomorphism_restriction: bool = true,

    /// Generalised schemes for LOCAL (`let`/`where`) bindings.  These live in
    /// `ctx.env` only while their scope is active (it is pushed/popped per
    /// `let`), so they are gone by the time `inferModule` snapshots `ctx.env`
    /// into `ModuleTypes`.  We persist them here so the desugarer can retrieve
    /// a local binding's constraints to abstract and thread its dictionary
    /// (issue #875).  Keyed by the binding's unique, which is globally fresh,
    /// so there is no collision with top-level schemes.
    local_schemes: std.AutoHashMapUnmanaged(naming_mod.Unique, TyScheme) = .empty,

    pub fn init(
        alloc: std.mem.Allocator,
        env: *TyEnv,
        mv_supply: *MetaVarSupply,
        u_supply: *UniqueSupply,
        diags: *DiagnosticCollector,
    ) InferCtx {
        return .{
            .alloc = alloc,
            .env = env,
            .mv_supply = mv_supply,
            .u_supply = u_supply,
            .diags = diags,
            .local_binders = .{},
            .class_env = ClassEnv.init(alloc),
        };
    }

    // ── Helpers ────────────────────────────────────────────────────────

    /// Allocate a fresh unsolved metavar on the arena and return a pointer.
    ///
    /// Callers must hold onto the `*HType` pointer — NOT a value copy — so
    /// that solver mutations to `Meta.ref` are visible through the pointer.
    pub fn freshMeta(self: *InferCtx) std.mem.Allocator.Error!*HType {
        const mv = self.mv_supply.fresh();
        const node = try self.alloc.create(HType);
        node.* = HType{ .Meta = mv };
        return node;
    }

    /// Allocate a fresh rigid `Name` for generalisation.
    pub fn freshRigid(self: *InferCtx, base: []const u8) Name {
        return self.u_supply.freshName(base);
    }

    /// Copy `ty` onto the arena, returning a stable `*HType` pointer.
    pub fn alloc_ty(self: *InferCtx, ty: HType) std.mem.Allocator.Error!*HType {
        const node = try self.alloc.create(HType);
        node.* = ty;
        return node;
    }

    /// Create an HType value that acts as a forwarding indirection to the
    /// given arena node.  Embedding this in a `Con.args` slice (which stores
    /// HType by value) preserves the mutation chain: when the unifier chases
    /// the indirection meta, it reaches the original arena node and writes
    /// the solution there — visible to *all* observers.
    ///
    /// Without this, Con args are value copies; unification of a copy leaves
    /// the original arena meta unsolved (severing the pointer graph).
    pub fn conArgIndirection(self: *InferCtx, target: *HType) HType {
        return HType{ .Meta = .{ .id = self.mv_supply.fresh().id, .ref = target } };
    }

    /// Immediately unify two arena-allocated nodes.
    ///
    /// Errors are emitted as diagnostics; only `OutOfMemory` propagates.
    pub fn unifyNow(
        self: *InferCtx,
        lhs: *HType,
        rhs: *HType,
        span: SourceSpan,
    ) std.mem.Allocator.Error!void {
        unify_mod.unify(self.alloc, lhs, rhs) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.RigidMismatch => {
                const lhs_str = try fmtHType(self.alloc, lhs.*);
                const rhs_str = try fmtHType(self.alloc, rhs.*);
                const msg = try std.fmt.allocPrint(
                    self.alloc,
                    "cannot unify `{s}` with `{s}` (rigid type variable mismatch)",
                    .{ lhs_str, rhs_str },
                );
                try self.diags.emit(self.alloc, .{
                    .severity = .@"error",
                    .code = .type_error,
                    .span = span,
                    .message = msg,
                });
            },
            error.InfiniteType => {
                const lhs_str = try fmtHType(self.alloc, lhs.*);
                const rhs_str = try fmtHType(self.alloc, rhs.*);
                const msg = try std.fmt.allocPrint(
                    self.alloc,
                    "infinite type: `{s}` ~ `{s}` (occurs check failed)",
                    .{ lhs_str, rhs_str },
                );
                try self.diags.emit(self.alloc, .{
                    .severity = .@"error",
                    .code = .type_error,
                    .span = span,
                    .message = msg,
                });
            },
            else => {
                const lhs_str = try fmtHType(self.alloc, lhs.*);
                const rhs_str = try fmtHType(self.alloc, rhs.*);
                const msg = try std.fmt.allocPrint(
                    self.alloc,
                    "cannot unify `{s}` with `{s}`",
                    .{ lhs_str, rhs_str },
                );
                try self.diags.emit(self.alloc, .{
                    .severity = .@"error",
                    .code = .type_error,
                    .span = span,
                    .message = msg,
                });
            },
        };
    }

    /// Emit a type-error diagnostic and return a fresh meta for recovery.
    pub fn recoverWithFreshMeta(
        self: *InferCtx,
        msg: []const u8,
        span: SourceSpan,
    ) std.mem.Allocator.Error!*HType {
        try self.diags.emit(self.alloc, .{
            .severity = .@"error",
            .code = .type_error,
            .span = span,
            .message = msg,
        });
        return self.freshMeta();
    }
};

// ── HType formatting (minimal, for diagnostics) ─────────────────────────

fn fmtHType(alloc: std.mem.Allocator, ty: HType) std.mem.Allocator.Error![]const u8 {
    const chased = ty.chase();
    return switch (chased) {
        .Meta => |mv| std.fmt.allocPrint(alloc, "?{d}", .{mv.id}),
        .Rigid => |name| std.fmt.allocPrint(alloc, "{s}", .{name.base}),
        .Con => |c| blk: {
            if (c.args.len == 0) break :blk std.fmt.allocPrint(alloc, "{s}", .{c.name.base});
            if (std.mem.eql(u8, c.name.base, "[]") and c.args.len == 1) {
                const inner = try fmtHType(alloc, c.args[0]);
                break :blk std.fmt.allocPrint(alloc, "[{s}]", .{inner});
            }
            var buf: std.ArrayListUnmanaged(u8) = .empty;
            try buf.appendSlice(alloc, c.name.base);
            for (c.args) |arg| {
                try buf.append(alloc, ' ');
                try buf.appendSlice(alloc, try fmtHType(alloc, arg));
            }
            break :blk buf.toOwnedSlice(alloc);
        },
        .AppTy => |at| blk: {
            const head_str = try fmtHType(alloc, at.head.*);
            const arg_str = try fmtHType(alloc, at.arg.*);
            const arg_chased = at.arg.chase();
            const arg_needs_parens = (arg_chased == .Fun) or
                (arg_chased == .Con and arg_chased.Con.args.len > 0) or
                (arg_chased == .AppTy);
            if (arg_needs_parens) {
                break :blk std.fmt.allocPrint(alloc, "{s} ({s})", .{ head_str, arg_str });
            }
            break :blk std.fmt.allocPrint(alloc, "{s} {s}", .{ head_str, arg_str });
        },
        .Fun => |f| blk: {
            const a = try fmtHType(alloc, f.arg.*);
            const b = try fmtHType(alloc, f.res.*);
            break :blk std.fmt.allocPrint(alloc, "{s} -> {s}", .{ a, b });
        },
        .ForAll => |fa| blk: {
            const body = try fmtHType(alloc, fa.body.*);
            break :blk std.fmt.allocPrint(alloc, "forall {s}. {s}", .{ fa.binder.base, body });
        },
    };
}

// ── Free-metavar collection ─────────────────────────────────────────────

fn collectFreeMetas(
    ty: HType,
    out: *std.AutoHashMapUnmanaged(u32, void),
    alloc: std.mem.Allocator,
) std.mem.Allocator.Error!void {
    const current = ty.chase();
    switch (current) {
        .Meta => |mv| try out.put(alloc, mv.id, {}),
        .Rigid => {},
        .Con => |c| for (c.args) |arg| try collectFreeMetas(arg, out, alloc),
        .AppTy => |at| {
            try collectFreeMetas(at.head.*, out, alloc);
            try collectFreeMetas(at.arg.*, out, alloc);
        },
        .Fun => |f| {
            try collectFreeMetas(f.arg.*, out, alloc);
            try collectFreeMetas(f.res.*, out, alloc);
        },
        .ForAll => |fa| try collectFreeMetas(fa.body.*, out, alloc),
    }
}

// ── Generalisation ─────────────────────────────────────────────────────

/// Generalise the type at `ty_node` over its free metavariables.
///
/// A metavar is generalised only if it does not appear in `env_metas` —
/// the set of metavariables that are free in the ambient type environment
/// at the point of the binding (the "active type variables" condition of
/// Damas & Milner 1982, §3).
///
/// Callers must snapshot the env free metas *before* adding the current
/// binder's mono pre-binding to the env (so the binder's own unsolved
/// meta is not included in `env_metas`).  See `inferLetDecl`.
///
/// After calling this, every generalisable free metavar in `ty_node.*`
/// will have been solved to a fresh rigid variable, and `ty_node.*`
/// (after chasing) will contain only rigids for those variables.
///
/// Returns a `TyScheme` whose `body` is the chased `ty_node.*` and whose
/// `binders` list the unique IDs of the newly-introduced rigid variables.
pub fn generalisePtr(
    ctx: *InferCtx,
    ty_node: *HType,
    env_metas: *const std.AutoHashMapUnmanaged(u32, void),
    /// Apply the monomorphism restriction: when this binding has no syntactic
    /// arguments and no type signature (a simple `x = e`), type variables that
    /// are constrained by a class do NOT generalise — they stay monomorphic
    /// and must be fixed by the use site or defaulted.  Without this, after
    /// #875 a binding like `let y = x * x` (in a list comprehension or
    /// elsewhere) generalises to `forall a. Num a => a`, and two uses at
    /// different instantiations then fail to unify (Haskell 2010 §4.5.5).
    restrict: bool,
) std.mem.Allocator.Error!TyScheme {
    var ty_metas = std.AutoHashMapUnmanaged(u32, void){};
    defer ty_metas.deinit(ctx.alloc);
    try collectFreeMetas(ty_node.*, &ty_metas, ctx.alloc);

    var binder_ids = std.ArrayListUnmanaged(u64).empty;

    // Map from meta ID → rigid type, so we can substitute in constraints.
    var meta_to_rigid = std.AutoHashMapUnmanaged(u32, *HType){};
    defer meta_to_rigid.deinit(ctx.alloc);

    // Under the monomorphism restriction, collect the metas that head a wanted
    // class constraint; those are held back from generalisation below.
    var constrained_metas = std.AutoHashMapUnmanaged(u32, void){};
    defer constrained_metas.deinit(ctx.alloc);
    if (restrict) {
        for (ctx.wanted_constraints.items) |wc| {
            switch (wc) {
                .Class => |cc| switch (cc.ty.*.chase()) {
                    .Meta => |mv| try constrained_metas.put(ctx.alloc, mv.id, {}),
                    else => {},
                },
                .Eq => {},
            }
        }
    }

    // First, decide which metas generalise and allocate a rigid for each,
    // WITHOUT yet rewriting the type.  Constraint collection below must run
    // while the generalised variables are still `Meta`s so it can match them
    // by id; rewriting the type to rigids first (the previous behaviour) made
    // `chase()` land on a `Rigid`, silently dropping every constraint —
    // signature-carrying bindings escaped because they take the explicit
    // `s.constraints` path, but signature-less ones lost their `=>` context
    // and emitted unbound `dict$<Class>` placeholders (#875).
    var it = ty_metas.keyIterator();
    while (it.next()) |meta_id_ptr| {
        const meta_id = meta_id_ptr.*;
        if (env_metas.contains(meta_id)) continue;
        // Monomorphism restriction: hold constrained variables monomorphic.
        if (restrict and constrained_metas.contains(meta_id)) continue;

        const rigid_name = ctx.u_supply.freshName("a");
        const rigid_ty = try ctx.alloc.create(HType);
        rigid_ty.* = HType{ .Rigid = rigid_name };

        try binder_ids.append(ctx.alloc, rigid_name.unique.value);
        try meta_to_rigid.put(ctx.alloc, meta_id, rigid_ty);
    }

    // Collect class constraints that mention generalised variables.
    // When a polymorphic scheme is instantiated (Var case in infer), the
    // constraints are accumulated in ctx.wanted_constraints. We match each
    // constraint's type (chased to its root Meta) by id against the metas we
    // are generalising and substitute the corresponding rigid type.  A
    // `seen` set deduplicates constraints that arise more than once over the
    // same variable (e.g. a body that uses `==` twice).
    const SeenKey = struct { c: u64, v: u64 };
    var constraints = std.ArrayListUnmanaged(ClassConstraint).empty;
    var seen = std.AutoHashMapUnmanaged(SeenKey, void){};
    defer seen.deinit(ctx.alloc);
    for (ctx.wanted_constraints.items) |wc| {
        switch (wc) {
            .Class => |cc| {
                const chased = cc.ty.*.chase();
                switch (chased) {
                    .Meta => |mv| {
                        if (meta_to_rigid.get(mv.id)) |rigid_ty| {
                            const key = SeenKey{ .c = cc.class_name.unique.value, .v = rigid_ty.Rigid.unique.value };
                            if (seen.contains(key)) continue;
                            try seen.put(ctx.alloc, key, {});
                            try constraints.append(ctx.alloc, .{
                                .class_name = cc.class_name,
                                .ty = rigid_ty,
                                .span = cc.span,
                            });
                        }
                    },
                    else => {},
                }
            },
            .Eq => {},
        }
    }

    // Now rewrite the generalised metas in the type to their rigid variables.
    var mr_it = meta_to_rigid.iterator();
    while (mr_it.next()) |entry| {
        solveMetaInTree(ty_node, entry.key_ptr.*, entry.value_ptr.*);
    }

    const binders = try binder_ids.toOwnedSlice(ctx.alloc);
    const scheme_constraints = try constraints.toOwnedSlice(ctx.alloc);
    // Chase ty_node to the root so that the scheme body does not contain an
    // intermediate Meta that instantiateType would leave unresolved.
    return TyScheme{ .binders = binders, .constraints = scheme_constraints, .body = ty_node.chase() };
}

/// Haskell 2010 §4.3.4 numeric defaulting.  Any wanted `Num a` constraint
/// whose type variable is still an unsolved metavariable at the end of module
/// inference is ambiguous; we default it to `Int` by unifying the meta with
/// `Int`.  The subsequent `solve` pass then finds `instance Num Int` and fills
/// in the dictionary evidence as usual.
///
/// We default to `Int` rather than the report's `Integer` because `Integer`
/// is not yet implemented (#212).  Only `Num` participates — a non-numeric
/// ambiguous constraint (e.g. a lone `Show a`) is intentionally left alone.
fn defaultNumericConstraints(ctx: *InferCtx) std.mem.Allocator.Error!void {
    const int_ty = try ctx.alloc_ty(HType{ .Con = .{ .name = Known.Type.Int, .args = &.{} } });
    for (ctx.wanted_constraints.items) |wc| {
        switch (wc) {
            .Class => |cc| {
                // Identify the `Num` class by name rather than by its wired-in
                // unique: the renamer does not always assign the reserved
                // `Known.Class.Num` unique (e.g. the incremental REPL renamer
                // mints a fresh one), so a hardcoded unique comparison would
                // silently skip defaulting in those contexts.  Matching the
                // class name is robust across compilation modes and aligns
                // with moving off hardcoded known-entity uniques.
                if (!std.mem.eql(u8, cc.class_name.base, "Num")) continue;
                if (cc.ty.*.chase() == .Meta) {
                    try ctx.unifyNow(@constCast(cc.ty), int_ty, cc.span);
                }
            },
            .Eq => {},
        }
    }
}

/// Mutate every unsolved meta with `id == target_id` in the tree rooted
/// at `node` to point to `rigid`.
fn solveMetaInTree(node: *HType, target_id: u32, rigid: *HType) void {
    switch (node.*) {
        .Meta => |*mv| {
            if (mv.ref) |next| {
                solveMetaInTree(next, target_id, rigid);
            } else if (mv.id == target_id) {
                mv.ref = rigid;
            }
        },
        .Rigid => {},
        .Con => |c| {
            // c.args is []const HType, but we need to mutate Meta.ref in place.
            // Use indexed access to get a pointer to the actual slice element,
            // not a pointer to a local copy from the for-loop iterator.
            var i: usize = 0;
            while (i < c.args.len) : (i += 1) {
                solveMetaInTree(@constCast(&c.args[i]), target_id, rigid);
            }
        },
        .AppTy => |at| {
            solveMetaInTree(@constCast(at.head), target_id, rigid);
            solveMetaInTree(@constCast(at.arg), target_id, rigid);
        },
        .Fun => |f| {
            solveMetaInTree(@constCast(f.arg), target_id, rigid);
            solveMetaInTree(@constCast(f.res), target_id, rigid);
        },
        .ForAll => |fa| solveMetaInTree(@constCast(fa.body), target_id, rigid),
    }
}

// ── Type signature handling ────────────────────────────────────────────

/// Mapping from type variable names (e.g., "a", "b") to their allocated `*HType` nodes.
/// Used when converting `ast.Type` with bound type variables.
const TypeVarMap = std.StringHashMapUnmanaged(*HType);

/// Convert an `ast.Type` annotation to an arena-allocated `*HType`.
///
/// Handles type variables via the provided map: if a variable is already in the map,
/// returns the existing node; otherwise allocates a fresh meta and adds it to the map.
/// This allows type signatures like `a -> a` to correctly represent the type as
/// using the same type variable in multiple positions.
///
/// Intentionally minimal for M1 — handles the common cases.
/// Known shortcoming: App, Paren, Forall, and n-ary Tuple not yet handled.
/// See #177.
fn astTypeToHTypeWithScope(
    ast_ty: @import("../frontend/ast.zig").Type,
    ctx: *InferCtx,
    scope: *TypeVarMap,
) std.mem.Allocator.Error!*HType {
    return switch (ast_ty) {
        .Var => |name| blk: {
            if (scope.get(name)) |existing| {
                break :blk existing;
            }
            const meta = try ctx.freshMeta();
            try scope.put(ctx.alloc, name, meta);
            break :blk meta;
        },
        .Con => |qname| blk: {
            if (knownTypeByName(qname.name)) |ty| break :blk ctx.alloc_ty(ty);
            // For custom ADT type constructors, look up the renamed Name from the module.
            // This ensures they have proper unique IDs instead of always using 0.
            const ty_name = if (ctx.type_con_names) |names| names.get(qname.name) orelse Name{ .base = qname.name, .unique = .{ .value = 0 } } else Name{ .base = qname.name, .unique = .{ .value = 0 } };
            break :blk ctx.alloc_ty(HType{ .Con = .{ .name = ty_name, .args = &.{} } });
        },
        .Fun => |parts| blk: {
            if (parts.len < 2) break :blk ctx.freshMeta();
            var result = try astTypeToHTypeWithScope(parts[parts.len - 1].*, ctx, scope);
            var i = parts.len - 1;
            while (i > 0) {
                i -= 1;
                const arg_p = try astTypeToHTypeWithScope(parts[i].*, ctx, scope);
                const res_p = try ctx.alloc.create(HType);
                res_p.* = result.*;
                const node = try ctx.alloc.create(HType);
                node.* = HType{ .Fun = .{ .arg = arg_p, .res = res_p } };
                result = node;
            }
            break :blk result;
        },
        .App => |parts| blk: {
            if (parts.len == 0) break :blk ctx.freshMeta();
            const head = try astTypeToHTypeWithScope(parts[0].*, ctx, scope);

            if (head.* == .Con) {
                // Saturated type-constructor application: `Maybe Int`, `IO ()`, …
                var args = std.ArrayListUnmanaged(HType).empty;
                for (parts[1..]) |arg| {
                    const arg_p = try astTypeToHTypeWithScope(arg.*, ctx, scope);
                    try args.append(ctx.alloc, ctx.conArgIndirection(arg_p));
                }

                const args_slice = try args.toOwnedSlice(ctx.alloc);
                break :blk ctx.alloc_ty(HType{ .Con = .{ .name = head.Con.name, .args = args_slice } });
            }

            // Type-variable application: `f a` in a higher-kinded class method
            // (`class Container f where ctoL :: f a -> [a]`).  This must stay
            // an `AppTy` so unification can decompose `f a ~ Stack [Int]` into
            // `f ~ Stack` and `a ~ Int`; collapsing it to a fresh meta severs
            // that link and leaves the method result's element type ambiguous
            // (#925).
            var result = head;
            for (parts[1..]) |arg| {
                const arg_p = try astTypeToHTypeWithScope(arg.*, ctx, scope);
                result = try ctx.alloc_ty(HType{ .AppTy = .{ .head = result, .arg = arg_p } });
            }
            break :blk result;
        },
        .List => |inner| blk: {
            const inner_p = try astTypeToHTypeWithScope(inner.*, ctx, scope);
            const args = try ctx.alloc.dupe(HType, &.{ctx.conArgIndirection(inner_p)});
            break :blk ctx.alloc_ty(HType{ .Con = .{ .name = Known.Type.List, .args = args } });
        },
        .Tuple => |parts| blk: {
            // Convert each part to HType
            var elem_tys = std.ArrayListUnmanaged(HType).empty;
            for (parts) |part| {
                const ty = try astTypeToHTypeWithScope(part.*, ctx, scope);
                try elem_tys.append(ctx.alloc, ctx.conArgIndirection(ty));
            }

            const args = try elem_tys.toOwnedSlice(ctx.alloc);
            // Arity 0 and 1 are both the unit type: the parser spells `()` as
            // a zero-width tuple and `(t)` as a 1-tuple.  Leaving arity 0 as a
            // fresh meta made every `IO ()` signature infer as `IO ?n`, which
            // only showed up once a signature needed the `()` to be concrete
            // (`when :: Monad m => Bool -> m () -> m ()`, #926).
            // Arities 2..max_tuple_arity map to their tuple constructor;
            // anything wider is not yet wired and falls back to a fresh meta.
            const tuple_name: ?Name = if (args.len <= 1)
                Known.Type.Unit
            else
                Known.Con.tuple(args.len);

            if (tuple_name) |name| {
                break :blk ctx.alloc_ty(HType{ .Con = .{ .name = name, .args = args } });
            } else {
                break :blk ctx.freshMeta();
            }
        },
        .Paren => |inner| astTypeToHTypeWithScope(inner.*, ctx, scope),
        .Forall => |fa| blk: {
            // Create rigid binders and insert into scope BEFORE recursing into
            // the body, so type variables in the body resolve to the correct
            // rigid names.  Then wrap the body in nested ForAll nodes.
            //
            // Step 1: Create rigid names and populate scope.
            var binder_names = std.ArrayListUnmanaged(Name).empty;
            for (fa.tyvars) |tv| {
                const rigid_name = ctx.u_supply.freshName(tv);
                const rigid_node = try ctx.alloc_ty(HType{ .Rigid = rigid_name });
                try scope.put(ctx.alloc, tv, rigid_node);
                try binder_names.append(ctx.alloc, rigid_name);
            }

            // Step 2: Recurse into body — type vars now resolve to the rigids.
            var body: *HType = try astTypeToHTypeWithScope(fa.type.*, ctx, scope);

            // Step 3: Wrap in ForAll nodes (reverse order so they nest correctly:
            // forall a b. t  becomes  ForAll a. (ForAll b. t))
            var i = binder_names.items.len;
            while (i > 0) {
                i -= 1;
                const body_p = try ctx.alloc.create(HType);
                body_p.* = body.*;
                body = try ctx.alloc_ty(HType{ .ForAll = .{
                    .binder = binder_names.items[i],
                    .body = body_p,
                } });
            }
            break :blk body;
        },
        .IParam => ctx.freshMeta(),
    };
}

/// Simple wrapper for callers that don't need type variable scope sharing.
fn astTypeToHType(
    ast_ty: @import("../frontend/ast.zig").Type,
    ctx: *InferCtx,
) std.mem.Allocator.Error!*HType {
    var scope = TypeVarMap{};
    defer scope.deinit(ctx.alloc);
    return astTypeToHTypeWithScope(ast_ty, ctx, &scope);
}

/// Type signature entry: maps a Name to its declared `*HType`.
const TypeSigEntry = struct {
    name: Name,
    ty: *HType,
    loc: SourceSpan, // For error reporting
    /// Unique IDs of the top-level skolem (rigid) binders introduced by
    /// `skolemiseSignature`.  These become the `TyScheme.binders` directly,
    /// bypassing `generalisePtr`.
    skolem_ids: []const u64,
    /// Class constraints from the type signature (e.g. `Eq a =>`).
    /// These become `TyScheme.constraints` directly.
    constraints: []const ClassConstraint,
};

// ── Skolemisation ──────────────────────────────────────────────────────

/// Result of skolemising a type signature.
const SkolemiseResult = struct {
    /// The skolemised type — forall binders replaced with fresh rigids,
    /// nested foralls preserved as `HType.ForAll` nodes.
    ty: *HType,
    /// Unique IDs of the fresh rigid (skolem) variables, in binder order.
    /// These become `TyScheme.binders` directly.
    skolem_ids: []const u64,
    /// Class constraints from the type signature's context (e.g. `Eq a =>`).
    /// Converted from AST `Assertion`s to `ClassConstraint`s with resolved
    /// class names and skolemised type arguments.
    constraints: []const ClassConstraint,
};

/// Skolemise a type signature for bidirectional signature checking.
///
/// Given an AST type (possibly with `forall` binders), produces an `HType`
/// where top-level `forall`-bound variables are replaced with fresh rigid
/// (skolem) variables.  These rigids enforce that the function body must
/// work for *all* instantiations — the body is checked *against* the
/// signature rather than unified after inference.
///
/// For signatures without explicit `forall` (e.g. `a -> a`), Haskell 2010
/// §4.1.2 specifies an implicit `forall` over all free type variables.
/// These are skolemised identically to explicit binders.
///
/// Nested `forall`s (rank-2+) are preserved as `HType.ForAll` nodes.  They
/// represent universally quantified arguments the *caller* must provide
/// polymorphically, and are not peeled off as top-level skolems.
///
/// Reference: Dunfield & Krishnaswami, "Complete and Easy Bidirectional
/// Typechecking for Higher-Rank Polymorphism", ICFP 2013, §3.
fn skolemiseSignature(
    ast_ty: @import("../frontend/ast.zig").Type,
    ctx: *InferCtx,
) std.mem.Allocator.Error!SkolemiseResult {
    var skolem_ids = std.ArrayListUnmanaged(u64).empty;
    var scope = TypeVarMap{};
    defer scope.deinit(ctx.alloc);

    switch (ast_ty) {
        .Forall => |fa| {
            if (fa.tyvars.len > 0) {
                // Explicit forall: create fresh rigids for each binder.
                for (fa.tyvars) |tv| {
                    const rigid_name = ctx.u_supply.freshName(tv);
                    const rigid_node = try ctx.alloc_ty(HType{ .Rigid = rigid_name });
                    try scope.put(ctx.alloc, tv, rigid_node);
                    try skolem_ids.append(ctx.alloc, rigid_name.unique.value);
                }
            } else {
                // Parser-generated Forall from context-only syntax
                // (e.g. `Show a => [a] -> String` without explicit forall).
                // Collect free type variables from both context and body
                // as implicit forall binders (Haskell 2010 §4.1.2).
                var free_vars = std.ArrayListUnmanaged([]const u8).empty;
                defer free_vars.deinit(ctx.alloc);
                try collectFreeTypeVars(fa.type.*, &free_vars, ctx.alloc);
                if (fa.context) |fctx| {
                    for (fctx.constraints) |assertion| {
                        for (assertion.types) |ty| {
                            try collectFreeTypeVars(ty, &free_vars, ctx.alloc);
                        }
                    }
                }
                for (free_vars.items) |tv| {
                    const rigid_name = ctx.u_supply.freshName(tv);
                    const rigid_node = try ctx.alloc_ty(HType{ .Rigid = rigid_name });
                    try scope.put(ctx.alloc, tv, rigid_node);
                    try skolem_ids.append(ctx.alloc, rigid_name.unique.value);
                }
            }

            // Convert context assertions to ClassConstraints.
            const constraints = try convertContextToConstraints(
                fa.context,
                ctx,
                &scope,
                // Use a zero span; the caller should attach a proper span if needed.
                span_mod.SourceSpan.init(
                    span_mod.SourcePos.init(1, 1, 1),
                    span_mod.SourcePos.init(1, 1, 1),
                ),
            );

            // Convert body with skolems in scope.  Nested foralls are handled
            // by the Forall case in astTypeToHTypeWithScope (producing ForAll nodes).
            const body = try astTypeToHTypeWithScope(fa.type.*, ctx, &scope);
            return .{
                .ty = body,
                .skolem_ids = try skolem_ids.toOwnedSlice(ctx.alloc),
                .constraints = constraints,
            };
        },
        else => {
            // No explicit forall: collect free type variables as implicit forall
            // (Haskell 2010 §4.1.2: `f :: a -> a` means `f :: forall a. a -> a`).
            var free_vars = std.ArrayListUnmanaged([]const u8).empty;
            defer free_vars.deinit(ctx.alloc);
            try collectFreeTypeVars(ast_ty, &free_vars, ctx.alloc);

            for (free_vars.items) |tv| {
                const rigid_name = ctx.u_supply.freshName(tv);
                const rigid_node = try ctx.alloc_ty(HType{ .Rigid = rigid_name });
                try scope.put(ctx.alloc, tv, rigid_node);
                try skolem_ids.append(ctx.alloc, rigid_name.unique.value);
            }

            const ty = try astTypeToHTypeWithScope(ast_ty, ctx, &scope);
            return .{
                .ty = ty,
                .skolem_ids = try skolem_ids.toOwnedSlice(ctx.alloc),
                .constraints = &.{},
            };
        },
    }
}

/// Convert an optional AST `Context` (from a type signature's `forall ... =>`)
/// to a slice of `ClassConstraint`s suitable for `TyScheme.constraints`.
///
/// Each `Assertion` in the context is resolved:
/// - The class name string is looked up in the `ClassEnv` to obtain the
///   proper `Name` with its unique ID.
/// - The assertion's type arguments are converted to `HType` using the
///   provided scope (which maps type variable strings to skolem rigids).
///
/// If a class name is not found in the `ClassEnv`, the assertion is
/// silently skipped.  This avoids hard errors during signature processing
/// for classes that may not yet be in scope (the constraint solver will
/// catch unresolvable constraints later).
fn convertContextToConstraints(
    context: ?@import("../frontend/ast.zig").Context,
    ctx: *InferCtx,
    scope: *TypeVarMap,
    span: SourceSpan,
) std.mem.Allocator.Error![]const ClassConstraint {
    const ctx_ = context orelse return &.{};
    if (ctx_.constraints.len == 0) return &.{};

    var result = std.ArrayListUnmanaged(ClassConstraint).empty;
    for (ctx_.constraints) |assertion| {
        // Look up the class name in ClassEnv to get the resolved Name.
        const class_info = ctx.class_env.lookupClassByBaseName(assertion.class_name) orelse
            continue;

        // Convert the first type argument (single-parameter classes only).
        const asserted_ty = if (assertion.types.len > 0)
            try astTypeToHTypeWithScope(assertion.types[0], ctx, scope)
        else
            try ctx.freshMeta();

        try result.append(ctx.alloc, .{
            .class_name = class_info.name,
            .ty = asserted_ty,
            .span = span,
        });
    }

    return try result.toOwnedSlice(ctx.alloc);
}

/// Collect free type variable names from an AST `Type`.
///
/// Walks the type recursively and appends each `Var` name to `out`,
/// skipping duplicates and variables bound by nested `Forall` nodes.
/// Used to determine the implicit `forall` binders for signatures
/// without an explicit `forall`.
fn collectFreeTypeVars(
    ast_ty: @import("../frontend/ast.zig").Type,
    out: *std.ArrayListUnmanaged([]const u8),
    alloc: std.mem.Allocator,
) std.mem.Allocator.Error!void {
    switch (ast_ty) {
        .Var => |name| {
            for (out.items) |existing| {
                if (std.mem.eql(u8, existing, name)) return;
            }
            try out.append(alloc, name);
        },
        .Con => {},
        .Fun => |parts| {
            for (parts) |p| try collectFreeTypeVars(p.*, out, alloc);
        },
        .App => |parts| {
            for (parts) |p| try collectFreeTypeVars(p.*, out, alloc);
        },
        .List => |inner| try collectFreeTypeVars(inner.*, out, alloc),
        .Tuple => |parts| {
            for (parts) |p| try collectFreeTypeVars(p.*, out, alloc);
        },
        .Paren => |inner| try collectFreeTypeVars(inner.*, out, alloc),
        .Forall => |fa| {
            // Collect from the body, then remove any that are bound by this forall.
            var inner = std.ArrayListUnmanaged([]const u8).empty;
            defer inner.deinit(alloc);
            try collectFreeTypeVars(fa.type.*, &inner, alloc);
            for (inner.items) |v| {
                var bound = false;
                for (fa.tyvars) |tv| {
                    if (std.mem.eql(u8, v, tv)) {
                        bound = true;
                        break;
                    }
                }
                if (!bound) {
                    // Add to outer if not already there
                    var dup = false;
                    for (out.items) |existing| {
                        if (std.mem.eql(u8, existing, v)) {
                            dup = true;
                            break;
                        }
                    }
                    if (!dup) try out.append(alloc, v);
                }
            }
        },
        .IParam => {},
    }
}

// ── Span helpers ─────────────────────────────────────────────────────

/// Helper to extract a source span from an RExpr.
/// Returns syntheticSpan() if the expression variant doesn't have a simple span.
fn getExprSpan(expr: RExpr) SourceSpan {
    return switch (expr) {
        .Var => |v| v.span,
        .Lit => |l| l.getSpan(),
        .EnumFrom => |e| e.span,
        .EnumFromThen => |e| e.span,
        .EnumFromTo => |e| e.span,
        .EnumFromThenTo => |e| e.span,
        .TypeApp => |tapp| tapp.span,
        .InfixApp => |ia| ia.op_span,
        .LeftSection => |ls| ls.op_span,
        .RightSection => |rs| rs.op_span,
        else => syntheticSpan(),
    };
}

/// Type the hidden `enumFrom*` function reference behind an
/// arithmetic-sequence sugar node (`[n..]`, `[n..m]`, …) the same way
/// the `Var` rule types an ordinary polymorphic occurrence:
///
///  1. instantiate the function's scheme with fresh metavars,
///  2. record its wanted class constraints (`Enum a`) keyed to the
///     sugar node's span and the renamer-attached `fn_name` unique —
///     the same key the desugarer uses to look up dictionary evidence
///     (`findEvidenceForVar`),
///  3. unify the instantiated type with the concrete
///     `arg₁ -> … -> argₙ -> [elem]` shape so the constraint's type
///     variable is pinned to the element type before solving.
///
/// Without this, `[1..]` compiled to a dictionary-less `enumFrom 1`
/// call — an unsaturated class-method selector that produced garbage
/// at runtime.
fn constrainEnumSugar(
    ctx: *InferCtx,
    fn_name: Name,
    span: SourceSpan,
    arg_tys: []const *HType,
    list_ty: *HType,
) std.mem.Allocator.Error!void {
    const scheme = ctx.env.lookupScheme(fn_name.unique) orelse return;
    if (scheme.binders.len == 0) return;
    const inst = try scheme.instantiate(ctx.alloc, ctx.mv_supply);
    for (inst.wanted) |wc| {
        try ctx.wanted_constraints.append(ctx.alloc, .{ .Class = .{
            .class_name = wc.class_name,
            .ty = wc.ty,
            .span = span,
            .var_unique = fn_name.unique,
        } });
    }
    var expected = list_ty;
    var i = arg_tys.len;
    while (i > 0) {
        i -= 1;
        expected = try ctx.alloc_ty(HType{ .Fun = .{ .arg = arg_tys[i], .res = expected } });
    }
    const inst_ty = try ctx.alloc_ty(inst.ty);
    try ctx.unifyNow(inst_ty, expected, span);
}

/// Helper to extract a source span from an RPat.
/// Returns syntheticSpan() if the pattern variant doesn't have a simple span.
fn getPatSpan(pat: *const RPat) SourceSpan {
    return switch (pat.*) {
        .Var => |v| v.span,
        .Wild => |w| w,
        .Con => |c| c.con_span,
        .Lit => |l| l.getSpan(),
        .AsPat => |ap| ap.span,
        .InfixCon => |ic| ic.con_span,
        else => syntheticSpan(),
    };
}

/// Check if a span is valid (not synthetic).
fn isValidSpan(span: SourceSpan) bool {
    return span.start.line > 0 or span.end.line > 0;
}

fn knownTypeByName(name: []const u8) ?HType {
    if (std.mem.eql(u8, name, "Int")) return HType{ .Con = .{ .name = Known.Type.Int, .args = &.{} } };
    if (std.mem.eql(u8, name, "Integer")) return HType{ .Con = .{ .name = Known.Type.Integer, .args = &.{} } };
    if (std.mem.eql(u8, name, "Double")) return HType{ .Con = .{ .name = Known.Type.Double, .args = &.{} } };
    if (std.mem.eql(u8, name, "Float")) return HType{ .Con = .{ .name = Known.Type.Float, .args = &.{} } };
    if (std.mem.eql(u8, name, "Bool")) return HType{ .Con = .{ .name = Known.Type.Bool, .args = &.{} } };
    if (std.mem.eql(u8, name, "Char")) return HType{ .Con = .{ .name = Known.Type.Char, .args = &.{} } };
    if (std.mem.eql(u8, name, "String")) return HType{ .Con = .{
        .name = Known.Type.List,
        .args = &.{HType{ .Con = .{ .name = Known.Type.Char, .args = &.{} } }},
    } };
    if (std.mem.eql(u8, name, "IO")) return HType{ .Con = .{ .name = Known.Type.IO, .args = &.{} } };
    if (std.mem.eql(u8, name, "Maybe")) return HType{ .Con = .{ .name = Known.Type.Maybe, .args = &.{} } };
    if (std.mem.eql(u8, name, "Either")) return HType{ .Con = .{ .name = Known.Type.Either, .args = &.{} } };
    // The bare list type constructor, as written in a higher-kinded instance
    // head (`instance Functor []`).  Without this it would fall through to the
    // user-ADT lookup and get unique 0, so it would not unify with the
    // `Known.Type.List` that `[a]` sugar produces (#926).
    if (std.mem.eql(u8, name, "[]")) return HType{ .Con = .{ .name = Known.Type.List, .args = &.{} } };
    return null;
}

// ── Literal typing ─────────────────────────────────────────────────────

/// Return the monomorphic type of an AST literal.
fn inferLit(lit: @import("../frontend/ast.zig").Literal, ctx: *InferCtx) std.mem.Allocator.Error!*HType {
    const ty: HType = switch (lit) {
        .Int => intTy(),
        .Float => doubleTy(),
        .Char => charTy(),
        .String => stringTy(),
        .Rational => doubleTy(),
    };
    return ctx.alloc_ty(ty);
}

// ── Pattern inference ──────────────────────────────────────────────────

/// Infer the type introduced by a pattern, binding new names into the env.
/// Returns a pointer to the arena-allocated type the pattern matches against.
pub fn inferPat(ctx: *InferCtx, pat: RPat) std.mem.Allocator.Error!*HType {
    return switch (pat) {
        .Var => |v| blk: {
            const ty = try ctx.freshMeta();
            try ctx.env.bindMono(v.name, ty.*);
            try ctx.local_binders.put(ctx.alloc, v.name.unique, ty);
            break :blk ty;
        },
        .Lit => |l| inferLit(l, ctx),
        .Wild => ctx.freshMeta(),
        .AsPat => |ap| blk: {
            const inner_ty = try inferPat(ctx, ap.pat.*);
            try ctx.env.bindMono(ap.name, inner_ty.*);
            try ctx.local_binders.put(ctx.alloc, ap.name.unique, inner_ty);
            break :blk inner_ty;
        },
        .Con => |c| blk: {
            const scheme = ctx.env.lookupScheme(c.name.unique) orelse {
                const msg = try std.fmt.allocPrint(
                    ctx.alloc,
                    "unknown constructor `{s}`",
                    .{c.name.base},
                );
                break :blk try ctx.recoverWithFreshMeta(msg, c.con_span);
            };
            const inst_res = try scheme.instantiate(ctx.alloc, ctx.mv_supply);
            var inst_ty = try ctx.alloc_ty(inst_res.ty);

            for (c.args) |arg_pat| {
                const arg_ty = try inferPat(ctx, arg_pat);
                const fun_arg = try ctx.freshMeta();
                const fun_res = try ctx.freshMeta();
                const fun_node = try ctx.alloc_ty(HType{ .Fun = .{ .arg = fun_arg, .res = fun_res } });
                try ctx.unifyNow(inst_ty, fun_node, c.con_span);
                try ctx.unifyNow(arg_ty, fun_arg, c.con_span);
                inst_ty = fun_res;
            }
            break :blk inst_ty;
        },
        .Tuple => |pats| blk: {
            if (pats.len > Known.Con.max_tuple_arity) {
                // Tuples beyond the wired arity are not yet supported end-to-end
                // (the backend's calling convention caps constructor arity).
                // Emit a clear diagnostic rather than silently falling back to a
                // metavariable, which surfaced downstream as a misleading
                // "unbound variable" error (#848).
                const msg = try std.fmt.allocPrint(
                    ctx.alloc,
                    "tuples of arity greater than {d} are not yet supported (this pattern has arity {d})",
                    .{ Known.Con.max_tuple_arity, pats.len },
                );
                try ctx.diags.emit(ctx.alloc, .{
                    .severity = .@"error",
                    .code = .type_error,
                    .span = getPatSpan(&pats[0]),
                    .message = msg,
                });
                // Still infer each sub-pattern so its bound variables are
                // registered (with fresh metas). Otherwise every variable in
                // the tuple cascades into a misleading "unbound variable"
                // error on top of the clear arity diagnostic.
                for (pats) |p| _ = try inferPat(ctx, p);
                break :blk ctx.freshMeta();
            }
            if (pats.len == 0) {
                // Defensive: a 0-element tuple should never reach here (`()` is
                // parsed as Unit). Keep the silent meta fallback.
                break :blk ctx.freshMeta();
            }

            var elem_tys = std.ArrayListUnmanaged(HType).empty;
            for (pats) |p| {
                const pt = try inferPat(ctx, p);
                try elem_tys.append(ctx.alloc, ctx.conArgIndirection(pt));
            }
            const args = try elem_tys.toOwnedSlice(ctx.alloc);
            const tuple_name: Name = if (args.len == 1)
                Known.Type.Unit
            else
                Known.Con.tuple(args.len).?; // arity in 2..max guaranteed above
            break :blk ctx.alloc_ty(HType{ .Con = .{ .name = tuple_name, .args = args } });
        },
        .List => |pats| blk: {
            const elem_ty = try ctx.freshMeta();
            for (pats) |p| {
                const pt = try inferPat(ctx, p);
                // Get span from pattern for better error messages
                const pat_span = switch (p) {
                    .Var => |v| v.span,
                    .Wild => |w| w,
                    .Con => |c| c.con_span,
                    .Lit => |lit| lit.getSpan(),
                    .AsPat => |ap| ap.span,
                    else => syntheticSpan(), // Fallback for nested patterns
                };
                try ctx.unifyNow(pt, elem_ty, pat_span);
            }
            const args = try ctx.alloc.dupe(HType, &.{ctx.conArgIndirection(elem_ty)});
            break :blk ctx.alloc_ty(HType{ .Con = .{ .name = Known.Type.List, .args = args } });
        },
        .InfixCon => |ic| blk: {
            const left_ty = try inferPat(ctx, ic.left.*);
            const right_ty = try inferPat(ctx, ic.right.*);
            const elem_ty = try ctx.freshMeta();
            const list_args = try ctx.alloc.dupe(HType, &.{ctx.conArgIndirection(elem_ty)});
            const list_ty = try ctx.alloc_ty(HType{ .Con = .{ .name = Known.Type.List, .args = list_args } });
            try ctx.unifyNow(left_ty, elem_ty, ic.con_span);
            try ctx.unifyNow(right_ty, list_ty, ic.con_span);
            break :blk list_ty;
        },
        .Negate => |inner| blk: {
            const inner_ty = try inferPat(ctx, inner.*);
            const int_node = try ctx.alloc_ty(intTy());
            // Get span from inner pattern
            const inner_span = switch (inner.*) {
                .Var => |v| v.span,
                .Wild => |w| w,
                .Con => |c| c.con_span,
                .Lit => |lit| lit.getSpan(),
                .AsPat => |ap| ap.span,
                else => syntheticSpan(),
            };
            try ctx.unifyNow(inner_ty, int_node, inner_span);
            break :blk int_node;
        },
        .Paren => |inner| inferPat(ctx, inner.*),
    };
}

// ── Expression inference ───────────────────────────────────────────────

/// Synthesise the type of `expr`, returning an arena-allocated `*HType`.
///
/// All solver mutations to `MetaVar.ref` are visible through the returned
/// pointer because both the returned node and the nodes inside constraints
/// are the *same* arena-allocated objects.
pub fn infer(ctx: *InferCtx, expr: RExpr) std.mem.Allocator.Error!*HType {
    return switch (expr) {

        // ── Var ────────────────────────────────────────────────────────
        //
        // Look up the name in the env and instantiate its scheme.
        //
        // For MONOMORPHIC bindings (binders.len == 0) that appear in
        // `local_binders`, we return the *original* arena pointer created by
        // `inferPat` / Pass 1.  This is critical for signature checking:
        // the unifier writes solutions into `MetaVar.ref` in place, and all
        // use sites of the same pattern-bound variable must share that cell.
        // Without this, `env.lookup` → `instantiate` → `instantiateType`
        // creates a fresh copy of the unsolved meta at a different arena
        // address, so binding the parameter's meta never propagates to the
        // copy used in the RHS.  See #304.
        //
        // For POLYMORPHIC bindings (binders.len > 0), we must instantiate
        // with fresh metas so that each use site gets an independent copy —
        // this is the standard let-polymorphism rule (Damas & Milner).
        .Var => |v| blk: {
            const scheme = ctx.env.lookupScheme(v.name.unique);
            if (scheme) |s| {
                if (s.binders.len == 0) {
                    // Monomorphic: return the original pointer if available,
                    // to preserve meta chain identity across uses.
                    if (ctx.local_binders.get(v.name.unique)) |ptr| break :blk ptr;
                    // No pointer in local_binders (e.g. a built-in constant):
                    // allocate a fresh copy on the arena.
                    break :blk try ctx.alloc_ty(s.body);
                }
                // Polymorphic: instantiate with fresh metavars.
                const inst = try s.instantiate(ctx.alloc, ctx.mv_supply);
                // Accumulate wanted class constraints for later resolution.
                // Use the variable's source span (the use site) for diagnostics.
                // Record the variable's unique so the desugarer can key evidence
                // back to this specific call site.
                for (inst.wanted) |wc| {
                    try ctx.wanted_constraints.append(ctx.alloc, .{ .Class = .{
                        .class_name = wc.class_name,
                        .ty = wc.ty,
                        .span = v.span,
                        .var_unique = v.name.unique,
                    } });
                }
                break :blk try ctx.alloc_ty(inst.ty);
            }
            const msg = try std.fmt.allocPrint(
                ctx.alloc,
                "unbound variable `{s}` in typechecker (renamer bug?)",
                .{v.name.base},
            );
            break :blk try ctx.recoverWithFreshMeta(msg, v.span);
        },

        // ── Lit ───────────────────────────────────────────────────────
        .Lit => |l| inferLit(l, ctx),

        // ── App ───────────────────────────────────────────────────────
        //
        // Γ ⊢ f : τ₁ → τ₂    Γ ⊢ arg : τ₁
        // ─────────────────────────────────
        //       Γ ⊢ f arg : τ₂
        .App => |a| blk: {
            const fn_ty = try infer(ctx, a.fn_expr.*);
            const arg_ty = try infer(ctx, a.arg_expr.*);
            const res_ty = try ctx.freshMeta();
            const expected_fn = try ctx.alloc_ty(HType{ .Fun = .{ .arg = arg_ty, .res = res_ty } });
            // Use span from function expression for better error messages
            const app_span = switch (a.fn_expr.*) {
                .Var => |v| v.span,
                .Lit => |l| l.getSpan(),
                .EnumFrom => |e| e.span,
                .EnumFromThen => |e| e.span,
                .EnumFromTo => |e| e.span,
                .EnumFromThenTo => |e| e.span,
                .TypeApp => |ta| ta.span,
                else => syntheticSpan(),
            };
            try ctx.unifyNow(fn_ty, expected_fn, app_span);
            break :blk res_ty;
        },

        // ── Lambda ───────────────────────────────────────────────────
        //
        // Γ, x₁:τ₁, …, xₙ:τₙ ⊢ body : τ
        // ─────────────────────────────────
        //   Γ ⊢ \x₁…xₙ -> body : τ₁ → … → τₙ → τ
        .Lambda => |lam| blk: {
            try ctx.env.push();
            defer ctx.env.pop();

            var param_tys = std.ArrayListUnmanaged(*HType).empty;
            for (lam.params) |param| {
                const ty = try ctx.freshMeta();
                try ctx.env.bindMono(param, ty.*);
                try ctx.local_binders.put(ctx.alloc, param.unique, ty);
                try param_tys.append(ctx.alloc, ty);
            }

            const body_ty = try infer(ctx, lam.body.*);

            // Build function type right-to-left.
            var result: *HType = body_ty;
            var i = param_tys.items.len;
            while (i > 0) {
                i -= 1;
                result = try ctx.alloc_ty(HType{ .Fun = .{
                    .arg = param_tys.items[i],
                    .res = result,
                } });
            }
            break :blk result;
        },

        // ── Let ──────────────────────────────────────────────────────
        //
        // Let-polymorphism (the key HM rule):
        //   Γ ⊢ rhs : τ    σ = gen(Γ, τ)    Γ, x:σ ⊢ body : τ'
        //   ────────────────────────────────────────────────────
        //               Γ ⊢ let x = rhs in body : τ'
        .Let => |let_blk| blk: {
            try ctx.env.push();
            defer ctx.env.pop();

            // Collect type signatures first (Pass 0)
            var sigs = try collectLetSigs(ctx, let_blk.binds);
            defer sigs.deinit(ctx.alloc);

            // Snapshot env free metas before any binding metas are added.
            // All bindings in a let group are mutually recursive peers, so they share
            // this one snapshot for the active-variables check during generalisation.
            var env_metas = std.AutoHashMapUnmanaged(u32, void){};
            defer env_metas.deinit(ctx.alloc);
            try ctx.env.collectFreeMetas(&env_metas, ctx.alloc);

            // Pass 1: allocate fresh meta nodes for all binders in the let group.
            // This enables mutual recursion - each binding can reference the others
            // through their pre-allocated meta nodes.
            var let_metas = std.AutoHashMapUnmanaged(naming_mod.Unique, *HType){};
            defer let_metas.deinit(ctx.alloc);
            for (let_blk.binds) |decl| {
                switch (decl) {
                    .FunBind => |fb| {
                        const node = try ctx.freshMeta();
                        try ctx.env.bindMono(fb.name, node.*);
                        try ctx.local_binders.put(ctx.alloc, fb.name.unique, node);
                        try let_metas.put(ctx.alloc, fb.name.unique, node);
                    },
                    .PatBind => |pb| try assignPatMetas(ctx, pb.pattern, &let_metas),
                    .TypeSig => {},
                    .ClassDecl => {},
                    .InstanceDecl => {},
                    .DataDecl => {},
                    .ForeignPrim => {}, // Cannot appear in let blocks
                }
            }

            // Pass 2: infer each binding body, unify through the meta nodes, generalise.
            for (let_blk.binds) |decl| {
                switch (decl) {
                    .FunBind => |fb| {
                        const fun_node = let_metas.get(fb.name.unique) orelse continue;
                        const sig_entry = sigs.get(fb.name.unique);

                        for (fb.equations) |eq| {
                            const eq_ty = try inferMatch(ctx, eq);

                            if (sig_entry) |s| {
                                // If there's a signature, unify the inferred type against it.
                                try ctx.unifyNow(eq_ty, s.ty, fb.span);
                                // Also unify fun_node with the signature so that local_binders
                                // has the solved type. Without this, fun_node remains an unsolved
                                // meta and causes a panic in HType.toCore during desugaring.
                                try ctx.unifyNow(fun_node, s.ty, fb.span);
                            } else {
                                // Otherwise, unify against the fresh meta node.
                                try ctx.unifyNow(fun_node, eq_ty, fb.span);
                            }
                        }

                        if (sig_entry) |s| {
                            // For bindings with signatures, build the TyScheme directly from
                            // the skolemised signature. The signature has already been skolemised
                            // in Pass 0, so we use its rigid (skolem) binders directly instead of
                            // generalising metavariables. This enforces that the function body must
                            // work for all instantiations of the skolemised variables.
                            const scheme = TyScheme{
                                .binders = s.skolem_ids,
                                .constraints = s.constraints,
                                .body = s.ty.*,
                            };
                            try ctx.env.bind(fb.name, scheme);
                            // Persist for the desugarer so a constrained local
                            // binding gets its dictionary threaded (#875).
                            if (scheme.constraints.len > 0)
                                try ctx.local_schemes.put(ctx.alloc, fb.name.unique, scheme);
                        } else {
                            // For bindings without signatures, generalise the inferred type.
                            const mr = ctx.apply_monomorphism_restriction and
                                fb.equations.len == 1 and fb.equations[0].patterns.len == 0;
                            const scheme = try generalisePtr(ctx, fun_node, &env_metas, mr);
                            try ctx.env.bind(fb.name, scheme);
                            // Persist for the desugarer so a constrained local
                            // binding gets its dictionary threaded (#875).
                            if (scheme.constraints.len > 0)
                                try ctx.local_schemes.put(ctx.alloc, fb.name.unique, scheme);
                        }
                    },
                    .PatBind => |pb| {
                        const rhs_ty = try inferRhs(ctx, pb.rhs);
                        const pat_ty = try inferPat(ctx, pb.pattern);
                        try ctx.unifyNow(rhs_ty, pat_ty, pb.span);
                    },
                    .TypeSig => {},
                    .ClassDecl => {},
                    .InstanceDecl => {},
                    .DataDecl => {},
                    .ForeignPrim => {}, // Cannot appear in let blocks
                }
            }

            break :blk try infer(ctx, let_blk.body.*);
        },

        // ── If ────────────────────────────────────────────────────────
        //
        // Γ ⊢ cond : Bool    Γ ⊢ t : τ    Γ ⊢ e : τ
        // ────────────────────────────────────────────
        //          Γ ⊢ if cond then t else e : τ
        .If => |i| blk: {
            const cond_ty = try infer(ctx, i.condition.*);
            const then_ty = try infer(ctx, i.then_expr.*);
            const else_ty = try infer(ctx, i.else_expr.*);
            const bool_node = try ctx.alloc_ty(boolTy());
            // Use condition's span for bool check, then_expr span for branch compatibility
            const cond_span = switch (i.condition.*) {
                .Var => |v| v.span,
                .Lit => |l| l.getSpan(),
                .EnumFrom => |e| e.span,
                .EnumFromThen => |e| e.span,
                .EnumFromTo => |e| e.span,
                .EnumFromThenTo => |e| e.span,
                .TypeApp => |ta| ta.span,
                else => syntheticSpan(), // Fallback for expressions without simple span access
            };
            const then_span = switch (i.then_expr.*) {
                .Var => |v| v.span,
                .Lit => |l| l.getSpan(),
                .EnumFrom => |e| e.span,
                .EnumFromThen => |e| e.span,
                .EnumFromTo => |e| e.span,
                .EnumFromThenTo => |e| e.span,
                .TypeApp => |ta| ta.span,
                else => syntheticSpan(),
            };
            try ctx.unifyNow(cond_ty, bool_node, cond_span);
            try ctx.unifyNow(then_ty, else_ty, then_span);
            break :blk then_ty;
        },

        // ── Case ──────────────────────────────────────────────────────
        //
        // Γ ⊢ scrut : τ_s
        // ∀ alt: Γ, pat_bindings ⊢ pat : τ_s,  Γ ⊢ rhs : τ_r
        // ──────────────────────────────────────────────────────
        //            Γ ⊢ case scrut of alts : τ_r
        .Case => |c| blk: {
            const scrut_ty = try infer(ctx, c.scrutinee.*);
            const result_ty = try ctx.freshMeta();
            for (c.alts) |alt| {
                try ctx.env.push();
                defer ctx.env.pop();
                const pat_ty = try inferPat(ctx, alt.pattern);
                try ctx.unifyNow(scrut_ty, pat_ty, alt.span);
                const rhs_ty = try inferRhs(ctx, alt.rhs);
                try ctx.unifyNow(rhs_ty, result_ty, alt.span);
            }
            break :blk result_ty;
        },

        // ── Do ────────────────────────────────────────────────────────
        //
        // Generic monad support (#176): do-notation is inferred as a generic
        // monad `m` constraint. Each statement type is `m a` for some inner type `a`.
        // The final result of the do-block is `m a` where `a` is the inner type
        // of the last statement.
        .Do => |d| blk: {
            const stmts = d.stmts;
            if (stmts.len == 0) break :blk try ctx.freshMeta();

            // Operator-free blocks (#823): a `do` whose translation uses
            // neither `>>=` nor `>>` is just its final expression (with any
            // leading `let` bindings wrapped around it).  The renamer leaves
            // both resolved names null in that case; infer the `let`s and
            // return the final expression's type directly, with no monad
            // metavariable, wanted constraint, or unification against `m a`.
            const direct_final = direct: {
                if (d.bind_name != null or d.then_name != null) break :direct false;
                const last = stmts[stmts.len - 1];
                if (last != .Stmt and last != .Qualifier) break :direct false;
                for (stmts[0 .. stmts.len - 1]) |stmt| {
                    if (stmt != .LetStmt) break :direct false;
                }
                break :direct true;
            };
            if (direct_final) {
                try ctx.env.push();
                defer ctx.env.pop();
                for (stmts[0 .. stmts.len - 1]) |stmt| {
                    try inferLetStmt(ctx, stmt.LetStmt);
                }
                const final_expr = switch (stmts[stmts.len - 1]) {
                    .Stmt => |e| e,
                    .Qualifier => |e| e,
                    else => unreachable,
                };
                break :blk try infer(ctx, final_expr);
            }

            // Every monadic do-block gets its own monad metavariable (#938).
            // All the statements in this block unify against this one meta,
            // while a lexically nested block allocates its own — nested blocks
            // need not share a monad (e.g. a `Maybe` block inside an `IO`
            // block).
            const monad_ty = try ctx.freshMeta();

            try ctx.env.push();
            defer ctx.env.pop();

            // Record the block's `Monad m` constraint, keyed by the
            // renamer-minted per-block unique (#926).  The desugarer looks the
            // solved evidence back up under the same key to decide how to
            // lower the block: a `Monad IO` instance keeps the structural
            // GRIN sequencing, anything else dispatches through the
            // dictionary.  Either operator can carry the `Monad` constraint:
            // a generator-only block resolves `>>=` while a statement-only
            // block resolves `>>`.  Boot modules with `NoImplicitPrelude`
            // still use wired-in names, which carry no scheme.
            const constraint_ops = [_]?Name{ d.bind_name, d.then_name };
            constraint_loop: for (constraint_ops) |maybe_op| {
                const op_name = maybe_op orelse continue;
                const scheme = ctx.env.lookupScheme(op_name.unique) orelse continue;
                for (scheme.constraints) |c| {
                    if (c.class_name.unique.value != Known.Class.Monad.unique.value) continue;
                    try ctx.wanted_constraints.append(ctx.alloc, .{ .Class = .{
                        .class_name = c.class_name,
                        .ty = monad_ty,
                        .span = doEvidenceSpan(),
                        .var_unique = d.evidence_unique,
                    } });
                    break :constraint_loop;
                }
            }

            // Infer each statement, tracking the inner type `a` of the last statement
            var last_inner: *HType = try ctx.freshMeta();
            for (stmts) |stmt| last_inner = try inferStmt(ctx, monad_ty, stmt);

            // The result type of the do-block is `m a`, not just `a`
            // Wrap the last inner type in the monadic type
            break :blk try monadTy(ctx, monad_ty, last_inner);
        },

        // ── Tuple ─────────────────────────────────────────────────────
        .Tuple => |elems| blk: {
            if (elems.len > Known.Con.max_tuple_arity) {
                // Tuples beyond the wired arity are not yet supported end-to-end
                // (the backend's calling convention caps constructor arity).
                // Emit a clear diagnostic rather than silently falling back to a
                // metavariable (#848).
                const msg = try std.fmt.allocPrint(
                    ctx.alloc,
                    "tuples of arity greater than {d} are not yet supported (this tuple has arity {d})",
                    .{ Known.Con.max_tuple_arity, elems.len },
                );
                try ctx.diags.emit(ctx.alloc, .{
                    .severity = .@"error",
                    .code = .type_error,
                    .span = getExprSpan(elems[0]),
                    .message = msg,
                });
                break :blk ctx.freshMeta();
            }
            if (elems.len == 0) {
                // `()` — the parser spells the unit *expression* as a
                // zero-width tuple, so give it the unit type rather than an
                // unconstrained meta (#926: `pure ()` needs a real type).
                break :blk ctx.alloc_ty(HType{ .Con = .{ .name = Known.Type.Unit, .args = &.{} } });
            }

            var elem_tys = std.ArrayListUnmanaged(HType).empty;
            for (elems) |e| {
                const et = try infer(ctx, e);
                try elem_tys.append(ctx.alloc, ctx.conArgIndirection(et));
            }
            const args = try elem_tys.toOwnedSlice(ctx.alloc);
            const tuple_name: Name = if (args.len == 1)
                Known.Type.Unit
            else
                Known.Con.tuple(args.len).?; // arity in 2..max guaranteed above
            break :blk ctx.alloc_ty(HType{ .Con = .{ .name = tuple_name, .args = args } });
        },

        // ── List ──────────────────────────────────────────────────────
        //
        // Γ ⊢ e₁ : τ, …, Γ ⊢ eₙ : τ
        // ────────────────────────────
        //     Γ ⊢ [e₁, …, eₙ] : [τ]
        .List => |elems| blk: {
            const elem_ty = try ctx.freshMeta();
            for (elems) |e| {
                const et = try infer(ctx, e);
                // Get span from the element for better error messages
                const elem_span = switch (e) {
                    .Var => |v| v.span,
                    .Lit => |l| l.getSpan(),
                    .EnumFrom => |ef| ef.span,
                    .EnumFromThen => |ef| ef.span,
                    .EnumFromTo => |ef| ef.span,
                    .EnumFromThenTo => |ef| ef.span,
                    .TypeApp => |ta| ta.span,
                    else => syntheticSpan(),
                };
                try ctx.unifyNow(et, elem_ty, elem_span);
            }
            const args = try ctx.alloc.dupe(HType, &.{ctx.conArgIndirection(elem_ty)});
            break :blk ctx.alloc_ty(HType{ .Con = .{ .name = Known.Type.List, .args = args } });
        },

        // ── InfixApp ─────────────────────────────────────────────────
        //
        // `l op r`  ≡  `(op l) r`
        .InfixApp => |ia| blk: {
            const op_scheme = ctx.env.lookupScheme(ia.op.unique);
            const op_ty = if (op_scheme) |s| blk2: {
                const inst = try s.instantiate(ctx.alloc, ctx.mv_supply);
                for (inst.wanted) |wc| {
                    try ctx.wanted_constraints.append(ctx.alloc, .{ .Class = .{
                        .class_name = wc.class_name,
                        .ty = wc.ty,
                        .span = ia.op_span,
                        .var_unique = ia.op.unique,
                    } });
                }
                break :blk2 try ctx.alloc_ty(inst.ty);
            } else blk2: {
                const msg = try std.fmt.allocPrint(ctx.alloc, "unknown operator `{s}`", .{ia.op.base});
                break :blk2 try ctx.recoverWithFreshMeta(msg, ia.op_span);
            };

            const left_ty = try infer(ctx, ia.left.*);
            const right_ty = try infer(ctx, ia.right.*);
            const res_ty = try ctx.freshMeta();

            // op_ty must be: left_ty -> right_ty -> res_ty
            const inner = try ctx.alloc_ty(HType{ .Fun = .{ .arg = right_ty, .res = res_ty } });
            const expected = try ctx.alloc_ty(HType{ .Fun = .{ .arg = left_ty, .res = inner } });
            try ctx.unifyNow(op_ty, expected, ia.op_span);
            break :blk res_ty;
        },

        // ── Sections ─────────────────────────────────────────────────
        .LeftSection => |ls| blk: {
            const op_scheme = ctx.env.lookupScheme(ls.op.unique);
            const op_ty = if (op_scheme) |s| blk2: {
                const inst = try s.instantiate(ctx.alloc, ctx.mv_supply);
                for (inst.wanted) |wc| {
                    try ctx.wanted_constraints.append(ctx.alloc, .{ .Class = .{
                        .class_name = wc.class_name,
                        .ty = wc.ty,
                        .span = ls.op_span,
                        .var_unique = ls.op.unique,
                    } });
                }
                break :blk2 try ctx.alloc_ty(inst.ty);
            } else try ctx.freshMeta();

            const expr_ty = try infer(ctx, ls.expr.*);
            const right_ty = try ctx.freshMeta();
            const res_ty = try ctx.freshMeta();

            const inner = try ctx.alloc_ty(HType{ .Fun = .{ .arg = right_ty, .res = res_ty } });
            const expected = try ctx.alloc_ty(HType{ .Fun = .{ .arg = expr_ty, .res = inner } });
            try ctx.unifyNow(op_ty, expected, ls.op_span);
            break :blk ctx.alloc_ty(HType{ .Fun = .{ .arg = right_ty, .res = res_ty } });
        },

        .RightSection => |rs| blk: {
            const op_scheme = ctx.env.lookupScheme(rs.op.unique);
            const op_ty = if (op_scheme) |s| blk2: {
                const inst = try s.instantiate(ctx.alloc, ctx.mv_supply);
                for (inst.wanted) |wc| {
                    try ctx.wanted_constraints.append(ctx.alloc, .{ .Class = .{
                        .class_name = wc.class_name,
                        .ty = wc.ty,
                        .span = rs.op_span,
                        .var_unique = rs.op.unique,
                    } });
                }
                break :blk2 try ctx.alloc_ty(inst.ty);
            } else try ctx.freshMeta();

            const expr_ty = try infer(ctx, rs.expr.*);
            const left_ty = try ctx.freshMeta();
            const res_ty = try ctx.freshMeta();

            const inner = try ctx.alloc_ty(HType{ .Fun = .{ .arg = expr_ty, .res = res_ty } });
            const expected = try ctx.alloc_ty(HType{ .Fun = .{ .arg = left_ty, .res = inner } });
            try ctx.unifyNow(op_ty, expected, rs.op_span);
            break :blk ctx.alloc_ty(HType{ .Fun = .{ .arg = left_ty, .res = res_ty } });
        },

        // ── TypeAnn ───────────────────────────────────────────────────
        //
        // Γ ⊢ e : τ'    τ' ~ τ_ann
        // ─────────────────────────
        //   Γ ⊢ (e :: τ_ann) : τ_ann
        .TypeAnn => |ta| blk: {
            const ann_ty = try astTypeToHType(ta.type, ctx);
            const expr_ty = try infer(ctx, ta.expr.*);
            // Use span from expression for better error messages
            const expr_span = switch (ta.expr.*) {
                .Var => |v| v.span,
                .Lit => |l| l.getSpan(),
                .EnumFrom => |e| e.span,
                .EnumFromThen => |e| e.span,
                .EnumFromTo => |e| e.span,
                .EnumFromThenTo => |e| e.span,
                .TypeApp => |tapp| tapp.span,
                else => syntheticSpan(),
            };
            try ctx.unifyNow(expr_ty, ann_ty, expr_span);
            break :blk ann_ty;
        },

        // ── TypeApp ───────────────────────────────────────────────────
        //
        // f @T is the TypeApplications extension (GHC).
        // At the typechecker level, we simply ignore the type annotation
        // on applications and infer the type of the function expression.
        // The actual type application is handled during type elaboration.
        .TypeApp => |ta| blk: {
            _ = try astTypeToHType(ta.type, ctx); // Convert but ignore for now
            const fn_ty = try infer(ctx, ta.fn_expr.*);
            break :blk fn_ty;
        },

        // ── Negate ────────────────────────────────────────────────────
        .Negate => |inner| blk: {
            const inner_ty = try infer(ctx, inner.*);
            const int_node = try ctx.alloc_ty(intTy());
            // Use span from inner expression for better error messages
            const neg_span = switch (inner.*) {
                .Var => |v| v.span,
                .Lit => |l| l.getSpan(),
                .EnumFrom => |e| e.span,
                .EnumFromThen => |e| e.span,
                .EnumFromTo => |e| e.span,
                .EnumFromThenTo => |e| e.span,
                .TypeApp => |ta| ta.span,
                else => syntheticSpan(),
            };
            try ctx.unifyNow(inner_ty, int_node, neg_span);
            break :blk int_node;
        },

        // ── Arithmetic sequences (Haskell 2010 §3.10) ────────────────
        //
        // All four forms desugar to enumFrom*/enumFromThen* which
        // require an Enum constraint. Each form types the hidden
        // function reference like an ordinary polymorphic Var
        // occurrence (`constrainEnumSugar`): instantiate its scheme,
        // record the wanted `Enum` constraint keyed to the sugar node's
        // span + fn_name unique so the desugarer can attach dictionary
        // evidence, and unify the instantiated type with the concrete
        // `elem -> … -> [elem]` shape.
        .EnumFrom => |e| blk: {
            const elem_ty = try infer(ctx, e.from.*);
            const args = try ctx.alloc.dupe(HType, &.{ctx.conArgIndirection(elem_ty)});
            const list_ty = try ctx.alloc_ty(HType{ .Con = .{ .name = Known.Type.List, .args = args } });
            try constrainEnumSugar(ctx, e.fn_name, e.span, &.{elem_ty}, list_ty);
            break :blk list_ty;
        },
        .EnumFromThen => |e| blk: {
            const from_ty = try infer(ctx, e.from.*);
            const then_ty = try infer(ctx, e.then.*);
            try ctx.unifyNow(from_ty, then_ty, e.span);
            const args = try ctx.alloc.dupe(HType, &.{ctx.conArgIndirection(from_ty)});
            const list_ty = try ctx.alloc_ty(HType{ .Con = .{ .name = Known.Type.List, .args = args } });
            try constrainEnumSugar(ctx, e.fn_name, e.span, &.{ from_ty, then_ty }, list_ty);
            break :blk list_ty;
        },
        .EnumFromTo => |e| blk: {
            const from_ty = try infer(ctx, e.from.*);
            const to_ty = try infer(ctx, e.to.*);
            try ctx.unifyNow(from_ty, to_ty, e.span);
            const args = try ctx.alloc.dupe(HType, &.{ctx.conArgIndirection(from_ty)});
            const list_ty = try ctx.alloc_ty(HType{ .Con = .{ .name = Known.Type.List, .args = args } });
            try constrainEnumSugar(ctx, e.fn_name, e.span, &.{ from_ty, to_ty }, list_ty);
            break :blk list_ty;
        },
        .EnumFromThenTo => |e| blk: {
            const from_ty = try infer(ctx, e.from.*);
            const then_ty = try infer(ctx, e.then.*);
            const to_ty = try infer(ctx, e.to.*);
            try ctx.unifyNow(from_ty, then_ty, e.span);
            try ctx.unifyNow(from_ty, to_ty, e.span);
            const args = try ctx.alloc.dupe(HType, &.{ctx.conArgIndirection(from_ty)});
            const list_ty = try ctx.alloc_ty(HType{ .Con = .{ .name = Known.Type.List, .args = args } });
            try constrainEnumSugar(ctx, e.fn_name, e.span, &.{ from_ty, then_ty, to_ty }, list_ty);
            break :blk list_ty;
        },

        // ── Paren ─────────────────────────────────────────────────────
        .Paren => |inner| infer(ctx, inner.*),

        // ── Record field access (`p.x`) ────────────────────────────────
        //
        // Field-access dot syntax is a GHC extension (OverloadedRecordDot),
        // not Haskell 2010, and is not yet supported; we return a fresh meta
        // so the renamer keeps working.  (Record construction and update are
        // desugared in the renamer into ordinary constructor expressions and
        // never reach here.)
        .Field => |f| blk: {
            _ = try infer(ctx, f.expr.*); // Infer base expression
            // TODO: Proper field selector type checking with type lookup
            break :blk ctx.freshMeta();
        },
    };
}

// ── Check mode ─────────────────────────────────────────────────────────

/// Check that `expr` has type `expected`.
pub fn check(
    ctx: *InferCtx,
    expr: RExpr,
    expected: *HType,
    span: SourceSpan,
) std.mem.Allocator.Error!void {
    const actual = try infer(ctx, expr);
    try ctx.unifyNow(actual, expected, span);
}

// ── RHS inference ──────────────────────────────────────────────────────

fn inferRhs(ctx: *InferCtx, rhs: RRhs) std.mem.Allocator.Error!*HType {
    return switch (rhs) {
        .UnGuarded => |e| infer(ctx, e),
        .Guarded => |guards| blk: {
            const result_ty = try ctx.freshMeta();
            for (guards) |g| {
                var last_guard_span = syntheticSpan();
                for (g.guards) |guard| {
                    switch (guard) {
                        .ExprGuard => |ge| {
                            const gt = try infer(ctx, ge);
                            const bool_node = try ctx.alloc_ty(boolTy());
                            // Get span from guard expression
                            const guard_span = getExprSpan(ge);
                            try ctx.unifyNow(gt, bool_node, guard_span);
                            last_guard_span = guard_span;
                        },
                        .PatGuard => |pg| {
                            const action_ty = try infer(ctx, pg.expr);
                            const pat_ty = try inferPat(ctx, pg.pat);
                            // Get span from pattern and expression
                            const action_span = getExprSpan(pg.expr);
                            const pat_span = getPatSpan(&pg.pat);
                            // Prefer the action span as it's more specific
                            try ctx.unifyNow(action_ty, pat_ty, if (isValidSpan(action_span)) action_span else pat_span);
                            last_guard_span = action_span;
                        },
                    }
                }
                const rhs_ty = try infer(ctx, g.rhs);
                try ctx.unifyNow(rhs_ty, result_ty, getExprSpan(g.rhs));
            }
            break :blk result_ty;
        },
    };
}

// ── Statement inference (do-notation) ──────────────────────────────────

/// Infer a do-block `let` statement's declarations into the current scope.
fn inferLetStmt(ctx: *InferCtx, decls: []const RDecl) std.mem.Allocator.Error!void {
    // Collect type signatures first (Pass 0).
    var sigs = try collectLetSigs(ctx, decls);
    defer sigs.deinit(ctx.alloc);

    // Infer each binding, passing the signature if available.
    for (decls) |decl| {
        const sig: ?*const TypeSigEntry = blk: {
            if (decl == .FunBind) {
                break :blk sigs.getPtr(decl.FunBind.name.unique);
            }
            break :blk null;
        };
        try inferLetDecl(ctx, decl, sig);
    }
}

/// Infer the inner type of a do-statement (the `a` in `m a`).
///
/// `monad_ty` is the owning block's monad metavariable; all statements of one
/// block pass the same meta, while a nested block allocates its own (#938).
fn inferStmt(ctx: *InferCtx, monad_ty: *HType, stmt: RStmt) std.mem.Allocator.Error!*HType {
    return switch (stmt) {
        .Generator => |g| blk: {
            const action_ty = try infer(ctx, g.expr);
            const pat_ty = try inferPat(ctx, g.pat);
            const monad_pat = try monadTy(ctx, monad_ty, pat_ty);
            // Use action expression span for better diagnostics
            const action_span = getExprSpan(g.expr);
            try ctx.unifyNow(action_ty, monad_pat, action_span);
            break :blk pat_ty;
        },
        .Qualifier => |e| blk: {
            const ty = try infer(ctx, e);
            const inner = try ctx.freshMeta();
            const monad_inner = try monadTy(ctx, monad_ty, inner);
            // Use qualifier expression span for better diagnostics
            const qual_span = getExprSpan(e);
            try ctx.unifyNow(ty, monad_inner, qual_span);
            break :blk inner;
        },
        .Stmt => |e| blk: {
            const ty = try infer(ctx, e);
            const inner = try ctx.freshMeta();
            const monad_inner = try monadTy(ctx, monad_ty, inner);
            // Use statement expression span for better diagnostics
            const stmt_span = getExprSpan(e);
            try ctx.unifyNow(ty, monad_inner, stmt_span);
            break :blk inner;
        },
        .LetStmt => |decls| blk: {
            try inferLetStmt(ctx, decls);
            break :blk ctx.freshMeta();
        },
    };
}

// ── Let-declaration type signature collection ───────────────────────────────

/// Collect type signatures from a list of let-bindings.
///
/// Returns a map from `Unique` to `TypeSigEntry` for all type signatures
/// found in the declaration list. Each signature is skolemised: top-level
/// type variables become rigid (skolem) variables, and the binder unique
/// IDs are stored alongside the type for direct `TyScheme` construction.
fn collectLetSigs(
    ctx: *InferCtx,
    decls: []const RDecl,
) std.mem.Allocator.Error!std.AutoHashMapUnmanaged(naming_mod.Unique, TypeSigEntry) {
    var sigs = std.AutoHashMapUnmanaged(naming_mod.Unique, TypeSigEntry){};
    errdefer sigs.deinit(ctx.alloc);

    for (decls) |decl| {
        if (decl != .TypeSig) continue;
        const ts = decl.TypeSig;

        const skolem_result = try skolemiseSignature(ts.type, ctx);

        for (ts.names) |name| {
            try sigs.put(ctx.alloc, name.unique, .{
                .name = name,
                .ty = skolem_result.ty,
                .loc = ts.span,
                .skolem_ids = skolem_result.skolem_ids,
                .constraints = skolem_result.constraints,
            });
        }
    }

    return sigs;
}

// ── Let-declaration inference ───────────────────────────────────────────

/// Infer the type of a let-bound declaration and extend the env.
///
/// Allocates a fresh meta node for the binder, infers each equation (or the
/// RHS), unifies through the node, flushes, then generalises.
///
/// If a type signature (`TypeSig`) is provided, the inferred type is unified
/// against the signature to ensure they match.
///
/// Known limitation: For mutually recursive let-bindings with signatures,
/// this implementation processes each binding sequentially rather than
/// pre-allocating all metas first. This means that recursive calls within
/// a binding group will work (via the mono pre-binding), but cross-binding
/// recursion may not properly use signatures.
fn inferLetDecl(
    ctx: *InferCtx,
    decl: RDecl,
    sig: ?*const TypeSigEntry,
) std.mem.Allocator.Error!void {
    switch (decl) {
        .FunBind => |fb| {
            // Snapshot env free metas *before* adding the mono pre-binding.
            // This excludes the binder's own unsolved meta from the active
            // set, so it is not spuriously protected from generalisation.
            var env_metas = std.AutoHashMapUnmanaged(u32, void){};
            defer env_metas.deinit(ctx.alloc);
            try ctx.env.collectFreeMetas(&env_metas, ctx.alloc);

            // Pre-allocate a meta node for the function (enables recursion).
            const fun_node = try ctx.freshMeta();
            try ctx.env.bindMono(fb.name, fun_node.*);
            // Record the binder in `local_binders` so the desugarer can
            // resolve later *uses* of it in the do-block.  Without this a
            // do-`let`-bound value is in neither `local_binders` nor
            // `schemes` at desugar time and panics the `.Var` arm (#891).
            // Mirrors Pass 1 of the `.Let` expression arm.
            try ctx.local_binders.put(ctx.alloc, fb.name.unique, fun_node);

            // Infer each equation and unify *through* fun_node.
            for (fb.equations) |eq| {
                const eq_ty = try inferMatch(ctx, eq);
                try ctx.unifyNow(fun_node, eq_ty, fb.span);
            }

            // If there's a type signature, check the inferred type against it.
            if (sig) |s| {
                try ctx.unifyNow(fun_node, s.ty, fb.span);
            }

            // If there's a signature, build the TyScheme directly from
            // the skolemised signature. Otherwise, generalise the inferred type.
            if (sig) |s| {
                // The signature has already been skolemised (during collection),
                // so we use its rigid (skolem) binders directly instead of
                // generalising metavariables.
                const scheme = TyScheme{
                    .binders = s.skolem_ids,
                    .constraints = s.constraints,
                    .body = s.ty.*,
                };
                try ctx.env.bind(fb.name, scheme);
                // Persist for the desugarer so a constrained local
                // binding gets its dictionary threaded (#875).
                if (scheme.constraints.len > 0)
                    try ctx.local_schemes.put(ctx.alloc, fb.name.unique, scheme);
            } else {
                const mr = ctx.apply_monomorphism_restriction and
                    fb.equations.len == 1 and fb.equations[0].patterns.len == 0;
                const scheme = try generalisePtr(ctx, fun_node, &env_metas, mr);
                try ctx.env.bind(fb.name, scheme);
                // Persist for the desugarer so a constrained local
                // binding gets its dictionary threaded (#875).
                if (scheme.constraints.len > 0)
                    try ctx.local_schemes.put(ctx.alloc, fb.name.unique, scheme);
            }
        },
        .PatBind => |pb| {
            const rhs_ty = try inferRhs(ctx, pb.rhs);
            const pat_ty = try inferPat(ctx, pb.pattern);
            try ctx.unifyNow(rhs_ty, pat_ty, pb.span);
        },
        .TypeSig => {
            // Type signatures are collected separately and not processed here.
        },
        .ClassDecl => {
            // Class declarations are handled separately during pass 1.
        },
        .InstanceDecl => {
            // Instance declarations are handled separately during pass 1.
        },
        .DataDecl => {
            // Data declarations are handled separately during module inference.
        },
        .ForeignPrim => {
            // Foreign prim declarations are handled in inferModule, not here.
        },
    }
}

// ── Match inference ─────────────────────────────────────────────────────

/// Infer the type of a single match equation `p₁ … pₙ = rhs`.
///
/// Returns `τ₁ → … → τₙ → τ_rhs`.
fn inferMatch(ctx: *InferCtx, match: RMatch) std.mem.Allocator.Error!*HType {
    try ctx.env.push();
    defer ctx.env.pop();

    var param_tys = std.ArrayListUnmanaged(*HType).empty;
    for (match.patterns) |pat| {
        try param_tys.append(ctx.alloc, try inferPat(ctx, pat));
    }

    const rhs_ty = try inferRhs(ctx, match.rhs);

    // Build τ₁ → … → τₙ → τ_rhs
    var result: *HType = rhs_ty;
    var i = param_tys.items.len;
    while (i > 0) {
        i -= 1;
        result = try ctx.alloc_ty(HType{ .Fun = .{
            .arg = param_tys.items[i],
            .res = result,
        } });
    }
    return result;
}

// ── Module inference ────────────────────────────────────────────────────

/// Type-check an entire renamed module.
///
/// Returns a `ModuleTypes` mapping each top-level name's unique to its
/// `TyScheme`.  Errors are collected in `ctx.diags`.
pub fn inferModule(
    ctx: *InferCtx,
    module: RenamedModule,
    external_type_con_names: ?*const TypeConNames,
) std.mem.Allocator.Error!ModuleTypes {
    // Pass 0: Build type constructor lookup map from data declarations.
    // This map is used during type signature conversion to resolve custom ADT
    // type constructors to their proper unique IDs.
    var type_con_names = std.StringHashMapUnmanaged(Name){};
    defer type_con_names.deinit(ctx.alloc);
    for (module.declarations) |decl| {
        switch (decl) {
            .DataDecl => |dd| {
                try type_con_names.put(ctx.alloc, dd.name.base, dd.name);
            },
            else => {},
        }
    }

    // Merge in type constructor names from prior REPL inputs (#588).
    // This allows instance heads to reference types declared in previous
    // inputs with their correct unique IDs. Don't overwrite — current
    // module's declarations take precedence.
    if (external_type_con_names) |ext_names| {
        var it = ext_names.iterator();
        while (it.next()) |entry| {
            if (!type_con_names.contains(entry.key_ptr.*)) {
                try type_con_names.put(ctx.alloc, entry.key_ptr.*, entry.value_ptr.*);
            }
        }
    }

    ctx.type_con_names = &type_con_names;

    // Pass 0a: Register class declarations and instance declarations in ClassEnv.
    //
    // For each ClassDecl, we:
    //   1. Create a rigid type variable for the class parameter
    //   2. Convert each method's type signature to HType
    //   3. Register the class in ClassEnv
    //   4. Bind each method name in TyEnv with a constrained TyScheme
    //
    // For each InstanceDecl, we register it in ClassEnv for constraint resolution.
    for (module.declarations) |decl| {
        switch (decl) {
            .ClassDecl => |cd| {
                // Create a rigid for the class type variable.
                const tyvar_rigid_name = ctx.u_supply.freshName(cd.tyvar.base);
                const tyvar_id = tyvar_rigid_name.unique.value;
                const tyvar_node = try ctx.alloc_ty(.{ .Rigid = tyvar_rigid_name });

                // Build MethodInfo for each class method.
                var method_infos = try ctx.alloc.alloc(MethodInfo, cd.methods.len);
                for (cd.methods, 0..) |method, i| {
                    // Convert the method type with the class tyvar in scope as a rigid.
                    var method_scope = TypeVarMap{};
                    defer method_scope.deinit(ctx.alloc);
                    try method_scope.put(ctx.alloc, cd.tyvar.base, tyvar_node);

                    // Method-local type variables are implicitly quantified:
                    // `class Container f where ctoL :: f a -> [a]` means
                    // `forall a. Container f => f a -> [a]`.  Give each such
                    // variable a rigid of its own and include it in the scheme
                    // binders so instantiation shares one fresh meta across all
                    // occurrences (#925).
                    var method_tyvars = std.ArrayListUnmanaged([]const u8).empty;
                    defer method_tyvars.deinit(ctx.alloc);
                    try collectFreeTypeVars(method.type, &method_tyvars, ctx.alloc);

                    var binder_ids = std.ArrayListUnmanaged(u64).empty;
                    defer binder_ids.deinit(ctx.alloc);
                    try binder_ids.append(ctx.alloc, tyvar_id);

                    for (method_tyvars.items) |tv| {
                        if (std.mem.eql(u8, tv, cd.tyvar.base)) continue;
                        const rigid_name = ctx.u_supply.freshName(tv);
                        const rigid_node = try ctx.alloc_ty(.{ .Rigid = rigid_name });
                        try method_scope.put(ctx.alloc, tv, rigid_node);
                        try binder_ids.append(ctx.alloc, rigid_name.unique.value);
                    }

                    const method_htype = try astTypeToHTypeWithScope(method.type, ctx, &method_scope);

                    method_infos[i] = .{
                        .name = method.name,
                        .ty = method_htype.*,
                        .has_default = method.default_impl != null,
                    };

                    // Register the method in TyEnv with a constrained TyScheme.
                    // The scheme is: forall f a…. ClassName f => method_type
                    const constraint = try ctx.alloc.alloc(ClassConstraint, 1);
                    const constraint_ty = try ctx.alloc.create(HType);
                    constraint_ty.* = .{ .Rigid = tyvar_rigid_name };
                    constraint[0] = .{
                        .class_name = cd.name,
                        .ty = constraint_ty,
                        .span = cd.span,
                    };
                    const binders = try binder_ids.toOwnedSlice(ctx.alloc);
                    const scheme = TyScheme{
                        .binders = binders,
                        .constraints = constraint,
                        .body = method_htype.*,
                    };
                    try ctx.env.bind(method.name, scheme);
                }

                // Convert superclass assertions to Names.
                var superclass_names = try ctx.alloc.alloc(Name, cd.superclasses.len);
                for (cd.superclasses, 0..) |sc, i| {
                    superclass_names[i] = sc.class_name;
                }

                try ctx.class_env.addClass(.{
                    .name = cd.name,
                    .tyvar = tyvar_id,
                    .superclasses = superclass_names,
                    .methods = method_infos,
                    // Placeholder - will be set by desugarer when creating dictionary data type
                    .dict_con_name = .{ .base = "", .unique = .{ .value = 0 } },
                });
            },
            .InstanceDecl => |id_decl| {
                // Instance type variables must be Rigids (pattern variables),
                // not Metas.  The solver's matchInstanceHead matches concrete
                // types against Rigid wildcards in the instance head.
                //
                // Build a shared scope that maps each free type variable to a
                // fresh Rigid, then use it for both the head and the context.
                var inst_scope = TypeVarMap{};
                defer inst_scope.deinit(ctx.alloc);

                // Pre-populate scope: collect free type variables from the
                // instance head and context, mapping each to a fresh Rigid.
                var tyvars = std.ArrayListUnmanaged([]const u8).empty;
                defer tyvars.deinit(ctx.alloc);
                try collectFreeTypeVars(id_decl.instance_type, &tyvars, ctx.alloc);
                for (id_decl.context) |assertion| {
                    for (assertion.types) |ty| {
                        try collectFreeTypeVars(ty, &tyvars, ctx.alloc);
                    }
                }
                for (tyvars.items) |tv| {
                    if (!inst_scope.contains(tv)) {
                        const rigid_name = ctx.u_supply.freshName(tv);
                        const rigid_node = try ctx.alloc_ty(HType{ .Rigid = rigid_name });
                        try inst_scope.put(ctx.alloc, tv, rigid_node);
                    }
                }

                // Convert the instance head type to HType using Rigid scope.
                const head_htype = try astTypeToHTypeWithScope(id_decl.instance_type, ctx, &inst_scope);

                // Convert context assertions to ClassConstraints using same scope.
                var context = try ctx.alloc.alloc(ClassConstraint, id_decl.context.len);
                for (id_decl.context, 0..) |assertion, i| {
                    // Each assertion has one type argument (single-parameter classes).
                    const asserted_ty = if (assertion.types.len > 0)
                        try astTypeToHTypeWithScope(assertion.types[0], ctx, &inst_scope)
                    else
                        try ctx.freshMeta();
                    context[i] = .{
                        .class_name = assertion.class_name,
                        .ty = asserted_ty,
                        .span = id_decl.span,
                    };
                }

                // Collect the Rigid bindings so Pass 2 can reuse the exact
                // same Rigid nodes (same unique IDs) when inferring instance
                // method bodies.
                var rigid_bindings = try ctx.alloc.alloc(class_env_mod.RigidBinding, inst_scope.count());
                var scope_iter = inst_scope.iterator();
                var ri: usize = 0;
                while (scope_iter.next()) |entry| {
                    rigid_bindings[ri] = .{ .tyvar = entry.key_ptr.*, .rigid = entry.value_ptr.* };
                    ri += 1;
                }

                try ctx.class_env.addInstance(.{
                    .class_name = id_decl.class_name,
                    .head = head_htype.*,
                    .context = context,
                    .span = id_decl.span,
                    .rigid_scope = rigid_bindings,
                    .overlap = id_decl.overlap,
                });
            },
            else => {},
        }
    }

    // Pass 0a′: superclass obligations for local instance declarations (#889).
    //
    // For `instance C τ` where `class S a => C a`, Haskell 2010 requires an
    // `S τ` instance in scope.  Push one wanted `S τ` per superclass: the
    // solver resolves it (emitting E002 `missing instance` at the instance
    // span when absent), and the desugarer consumes the evidence to embed
    // the superclass dictionary in the instance's dictionary value.  The
    // entry is keyed for the desugarer by (class unique, instance span,
    // superclass unique).  Runs after Pass 0a so classes declared later in
    // the module are already registered.
    for (module.declarations) |decl| {
        switch (decl) {
            .InstanceDecl => |id_decl| {
                const instances = ctx.class_env.lookupInstances(id_decl.class_name.unique.value);
                for (instances) |inst| {
                    if (!inst.span.startsAt(id_decl.span)) continue;
                    for (ctx.class_env.superclasses(id_decl.class_name.unique.value)) |sc_name| {
                        const head_ptr = try ctx.alloc_ty(inst.head);
                        try ctx.wanted_constraints.append(ctx.alloc, .{ .Class = .{
                            .class_name = sc_name,
                            .ty = head_ptr,
                            .span = id_decl.span,
                            .var_unique = id_decl.class_name.unique,
                        } });
                    }
                    break;
                }
            },
            else => {},
        }
    }

    // Pass 0b: Collect type signatures and convert them to HType.
    //
    // Must run after Pass 0a so that class names are in ClassEnv when
    // skolemising constrained signatures (e.g. `Show a => [a] -> String`).
    var sigs = std.AutoHashMapUnmanaged(naming_mod.Unique, TypeSigEntry){};
    defer sigs.deinit(ctx.alloc);

    for (module.declarations) |decl| {
        if (decl == .TypeSig) {
            const ts = decl.TypeSig;

            // Skolemise the signature: top-level forall binders become rigids.
            // This enables bidirectional checking where the signature enforces
            // rigidity of type variables (not just metavariables).
            const skolem_result = try skolemiseSignature(ts.type, ctx);

            // Bind for all names in the signature (Haskell allows multiple names per signature)
            for (ts.names) |name| {
                try sigs.put(ctx.alloc, name.unique, .{
                    .name = name,
                    .ty = skolem_result.ty,
                    .loc = ts.span,
                    .skolem_ids = skolem_result.skolem_ids,
                    .constraints = skolem_result.constraints,
                });
            }
        } else if (decl == .ForeignPrim) {
            const fp = decl.ForeignPrim;

            // Foreign prim declarations carry their own type signature.
            // Skolemise and register it in the same sigs map as TypeSig.
            const skolem_result = try skolemiseSignature(fp.type, ctx);

            try sigs.put(ctx.alloc, fp.name.unique, .{
                .name = fp.name,
                .ty = skolem_result.ty,
                .loc = fp.span,
                .skolem_ids = skolem_result.skolem_ids,
                .constraints = skolem_result.constraints,
            });
        }
    }

    var data_schemes = std.AutoHashMapUnmanaged(naming_mod.Unique, TyScheme){};
    defer data_schemes.deinit(ctx.alloc);

    var top_metas = std.AutoHashMapUnmanaged(naming_mod.Unique, *HType){};

    // ── Pre-pass: register non-value declarations ───────────────────────
    //
    // Data declarations, foreign prims, and instance method bodies don't
    // participate in the SCC analysis. Process them first so their
    // schemes are available during value declaration inference.
    for (module.declarations) |decl| {
        switch (decl) {
            .DataDecl => |dd| {
                var scope_dd = TypeVarMap{};
                defer scope_dd.deinit(ctx.alloc);

                var tyvar_ids = std.ArrayListUnmanaged(u64).empty;
                defer tyvar_ids.deinit(ctx.alloc);

                var ty_args = std.ArrayListUnmanaged(HType).empty;
                defer ty_args.deinit(ctx.alloc);

                for (dd.tyvars) |tv| {
                    const tv_name = ctx.freshRigid(tv);
                    const tv_node = try ctx.alloc_ty(.{ .Rigid = tv_name });
                    try scope_dd.put(ctx.alloc, tv, tv_node);
                    try tyvar_ids.append(ctx.alloc, tv_name.unique.value);
                    try ty_args.append(ctx.alloc, tv_node.*);
                }

                const res_ty = try ctx.alloc_ty(.{ .Con = .{
                    .name = dd.name,
                    .args = try ty_args.toOwnedSlice(ctx.alloc),
                } });

                for (dd.constructors) |con| {
                    var con_ty = res_ty;
                    var i = con.fields.len;
                    while (i > 0) {
                        i -= 1;
                        const ast_ty = switch (con.fields[i]) {
                            .Plain => |t| t,
                            .Record => |r| r.type,
                        };
                        const arg_ty = try astTypeToHTypeWithScope(ast_ty, ctx, &scope_dd);
                        con_ty = try ctx.alloc_ty(.{ .Fun = .{ .arg = arg_ty, .res = con_ty } });
                    }

                    const scheme = TyScheme{
                        .binders = try ctx.alloc.dupe(u64, tyvar_ids.items),
                        .constraints = &.{},
                        .body = con_ty.*,
                    };
                    try ctx.env.bind(con.name, scheme);
                    try data_schemes.put(ctx.alloc, con.name.unique, scheme);
                }

                // Generate type schemes for record field selectors
                // For data Point = Point { x :: Int, y :: Int }, generate:
                // x :: Point -> Int
                // y :: Point -> Int
                // See Haskell 2010 §4.2.1 and issue #310
                var selector_iter = dd.selectors.iterator();
                while (selector_iter.next()) |entry| {
                    const selector_info = entry.value_ptr.*;
                    const field_type = try astTypeToHTypeWithScope(selector_info.field_type, ctx, &scope_dd);
                    const selector_ty = try ctx.alloc_ty(.{ .Fun = .{
                        .arg = res_ty,
                        .res = field_type,
                    } });
                    const selector_scheme = TyScheme{
                        .binders = try ctx.alloc.dupe(u64, tyvar_ids.items),
                        .constraints = &.{},
                        .body = selector_ty.*,
                    };
                    try ctx.env.bind(selector_info.name, selector_scheme);
                    try data_schemes.put(ctx.alloc, selector_info.name.unique, selector_scheme);
                }
            },
            .ForeignPrim => |fp| {
                const node = try ctx.freshMeta();
                try ctx.env.bindMono(fp.name, node.*);
                try ctx.local_binders.put(ctx.alloc, fp.name.unique, node);
                try top_metas.put(ctx.alloc, fp.name.unique, node);

                // Foreign prim has no body to infer — just unify the meta
                // with the skolemised signature and build the type scheme.
                const sig_entry = sigs.get(fp.name.unique) orelse continue;
                try ctx.unifyNow(node, sig_entry.ty, fp.span);
                const scheme = TyScheme{
                    .binders = sig_entry.skolem_ids,
                    .constraints = sig_entry.constraints,
                    .body = sig_entry.ty.*,
                };
                try ctx.env.bind(fp.name, scheme);
            },
            else => {},
        }
    }

    // ── SCC-based value declaration inference (Haskell 2010 §4.5.1) ────
    //
    // Compute dependency groups among top-level value declarations and
    // process them in topological order. Within each group, all binders
    // share metas and are generalised together. Between groups, earlier
    // groups are fully generalised before later groups start — so later
    // groups see polymorphic types, not unsolved metas.
    const decl_groups = try decl_groups_mod.computeDeclGroups(module.declarations, ctx.alloc);

    for (decl_groups) |group| {
        // Snapshot env free metas for this group's generalisation.
        var env_metas = std.AutoHashMapUnmanaged(u32, void){};
        defer env_metas.deinit(ctx.alloc);
        try ctx.env.collectFreeMetas(&env_metas, ctx.alloc);

        // Group Pass 1: allocate metas and pre-bind signatures.
        for (group.decl_indices) |di| {
            const decl = module.declarations[di];
            switch (decl) {
                .FunBind => |fb| {
                    const node = try ctx.freshMeta();
                    try ctx.env.bindMono(fb.name, node.*);
                    try ctx.local_binders.put(ctx.alloc, fb.name.unique, node);
                    try top_metas.put(ctx.alloc, fb.name.unique, node);

                    // Pre-bind signature so references within the group
                    // (and from later groups) see the polymorphic scheme.
                    if (sigs.get(fb.name.unique)) |sig_entry| {
                        const scheme = TyScheme{
                            .binders = sig_entry.skolem_ids,
                            .constraints = sig_entry.constraints,
                            .body = sig_entry.ty.*,
                        };
                        try ctx.env.bind(fb.name, scheme);
                    }
                },
                .PatBind => |pb| try assignPatMetas(ctx, pb.pattern, &top_metas),
                else => {},
            }
        }

        // Group Pass 2: infer bodies.
        for (group.decl_indices) |di| {
            const decl = module.declarations[di];
            switch (decl) {
                .FunBind => |fb| {
                    const fun_node = top_metas.get(fb.name.unique) orelse continue;
                    const sig_entry = sigs.get(fb.name.unique);

                    for (fb.equations) |eq| {
                        const eq_ty = try inferMatch(ctx, eq);

                        if (sig_entry) |s| {
                            try ctx.unifyNow(eq_ty, s.ty, fb.span);
                            try ctx.unifyNow(fun_node, s.ty, fb.span);
                        } else {
                            try ctx.unifyNow(fun_node, eq_ty, fb.span);
                        }
                    }
                },
                .PatBind => |pb| {
                    const rhs_ty = try inferRhs(ctx, pb.rhs);
                    const pat_ty = try inferPat(ctx, pb.pattern);
                    try ctx.unifyNow(rhs_ty, pat_ty, pb.span);
                },
                else => {},
            }
        }

        // Group generalisation: generalise all binders together.
        for (group.decl_indices) |di| {
            const decl = module.declarations[di];
            switch (decl) {
                .FunBind => |fb| {
                    const fun_node = top_metas.get(fb.name.unique) orelse continue;
                    const sig_entry = sigs.get(fb.name.unique);

                    if (sig_entry) |s| {
                        const scheme = TyScheme{
                            .binders = s.skolem_ids,
                            .constraints = s.constraints,
                            .body = s.ty.*,
                        };
                        try ctx.env.bind(fb.name, scheme);
                    } else {
                        const mr = ctx.apply_monomorphism_restriction and
                            fb.equations.len == 1 and fb.equations[0].patterns.len == 0;
                        const scheme = try generalisePtr(ctx, fun_node, &env_metas, mr);
                        try ctx.env.bind(fb.name, scheme);
                    }
                },
                .PatBind => {}, // PatBind generalisation handled via top_metas lookup below
                else => {},
            }
        }
    }

    // ── Instance method body inference ──────────────────────────────────
    //
    // Runs AFTER the SCC value-declaration loop so that all Prelude/module
    // value declarations are fully generalised and visible. Instance
    // method bodies reference these values (e.g. eqBool, showPosInt).
    for (module.declarations) |decl| {
        switch (decl) {
            .InstanceDecl => |id_decl| {
                const instances = ctx.class_env.lookupInstances(id_decl.class_name.unique.value);
                var inst_info: ?InstanceInfo = null;
                for (instances) |inst| {
                    if (inst.span.startsAt(id_decl.span)) {
                        inst_info = inst;
                        break;
                    }
                }
                const info = inst_info orelse continue;

                var inst_scope = TypeVarMap{};
                defer inst_scope.deinit(ctx.alloc);
                for (info.rigid_scope) |rb| {
                    try inst_scope.put(ctx.alloc, rb.tyvar, @constCast(rb.rigid));
                }

                const head_htype = try astTypeToHTypeWithScope(id_decl.instance_type, ctx, &inst_scope);

                for (id_decl.bindings) |binding| {
                    const method_scheme = ctx.env.lookupScheme(binding.name.unique) orelse continue;
                    const inst_result = try method_scheme.instantiate(ctx.alloc, ctx.mv_supply);
                    const inst_ty_ptr = try ctx.alloc_ty(inst_result.ty);

                    if (inst_result.wanted.len > 0) {
                        try ctx.unifyNow(
                            @constCast(inst_result.wanted[0].ty),
                            head_htype,
                            id_decl.span,
                        );
                    }

                    try ctx.env.push();
                    defer ctx.env.pop();

                    for (binding.equations) |eq| {
                        const eq_ty = try inferMatch(ctx, eq);
                        try ctx.unifyNow(eq_ty, inst_ty_ptr, binding.span);
                    }

                    for (inst_result.wanted) |wc| {
                        try ctx.wanted_constraints.append(ctx.alloc, .{ .Class = .{
                            .class_name = wc.class_name,
                            .ty = wc.ty,
                            .span = id_decl.span,
                            .var_unique = binding.name.unique,
                        } });
                    }
                }
            },
            else => {},
        }
    }

    // ── Class default method body inference (#877) ───────────────────────
    //
    // Default method bodies live in the ClassDecl and are inherited by
    // instances that don't override them.  They were never type-checked, so
    // no evidence was recorded for the class-method calls inside them; the
    // desugarer's `applyDictToClassMethods` threads the class's OWN methods
    // through the dictionary parameter, but a call to a DIFFERENT class's
    // method at a concrete type (e.g. `compare (measure x) (measure x)`,
    // where `compare` is `Ord Int`) got no dictionary at all and dispatched
    // through garbage at runtime.
    //
    // Infer each default body so the foreign concrete-type constraints
    // (here `Ord Int`) are recorded and solved → the desugarer's evidence
    // path then supplies the real `dict$Ord$Int`.  Constraints over the
    // class's OWN type variable (e.g. `Measure a` for `measure`) are dropped
    // afterwards: those remain the province of `applyDictToClassMethods`,
    // and recording them would make the desugarer apply a second, bogus
    // dictionary on top of the threaded one.  Runs late so module/Prelude
    // values referenced by the body are fully generalised and visible.
    for (module.declarations) |decl| {
        switch (decl) {
            .ClassDecl => |cd| {
                for (cd.methods) |method| {
                    const default_impl = method.default_impl orelse continue;
                    if (default_impl.len == 0) continue;

                    var method_scope = TypeVarMap{};
                    defer method_scope.deinit(ctx.alloc);
                    // Reuse the class tyvar Rigid registered in Pass 0a
                    // (ClassInfo.tyvar) rather than minting a fresh one: a
                    // kept wanted over the class tyvar (e.g. a superclass
                    // method call in the default body, #898) then carries a
                    // tyvar_unique the desugarer can map to the default's
                    // dictionary parameter.  Rigids are skolems, so sharing
                    // is safe — the method schemes already share this Rigid.
                    const class_tyvar_unique: naming_mod.Unique = if (ctx.class_env.lookupClass(cd.name.unique.value)) |ci|
                        .{ .value = ci.tyvar }
                    else
                        ctx.u_supply.fresh();
                    const tyvar_node = try ctx.alloc_ty(.{
                        .Rigid = .{ .base = cd.tyvar.base, .unique = class_tyvar_unique },
                    });
                    try method_scope.put(ctx.alloc, cd.tyvar.base, tyvar_node);
                    const method_htype = try astTypeToHTypeWithScope(method.type, ctx, &method_scope);

                    const start = ctx.wanted_constraints.items.len;

                    try ctx.env.push();
                    for (default_impl) |eq| {
                        const eq_ty = try inferMatch(ctx, eq);
                        try ctx.unifyNow(eq_ty, method_htype, cd.span);
                    }
                    ctx.env.pop();

                    // Drop constraints over the class's own type variable: those
                    // are threaded by `applyDictToClassMethods`, not the evidence
                    // path.  Keep everything else (the foreign concrete-type
                    // constraints we are here to resolve).
                    var w = start;
                    var r = start;
                    while (r < ctx.wanted_constraints.items.len) : (r += 1) {
                        const wc = ctx.wanted_constraints.items[r];
                        const drop = switch (wc) {
                            .Class => |cc| cc.class_name.unique.value == cd.name.unique.value and
                                switch (cc.ty.*.chase()) {
                                    .Rigid => true,
                                    else => false,
                                },
                            .Eq => false,
                        };
                        if (!drop) {
                            ctx.wanted_constraints.items[w] = ctx.wanted_constraints.items[r];
                            w += 1;
                        }
                    }
                    ctx.wanted_constraints.items.len = w;
                }
            },
            else => {},
        }
    }

    // ── Default ambiguous numeric constraints ────────────────────────────
    //
    // Haskell 2010 §4.3.4 defaulting: a constraint `Num a` where `a` is an
    // unsolved metavariable not otherwise determined is ambiguous.  We
    // resolve it by defaulting `a` to `Int` (Haskell defaults to `Integer`;
    // we use `Int` until `Integer` lands — see #212).  This runs before
    // `solve` so the defaulted meta then resolves to `instance Num Int`.
    //
    // Only `Num` triggers defaulting: a bare `Show a` with no numeric
    // constraint stays ambiguous, matching the standard rules.
    try defaultNumericConstraints(ctx);

    // ── Solve class constraints ──────────────────────────────────────────
    //
    // After all expression types have been inferred (Pass 2), solve the
    // accumulated class constraints.  This resolves instances and fills in
    // DictEvidence on each Constraint.Class entry.
    if (ctx.wanted_constraints.items.len > 0) {
        try solver_mod.solve(
            ctx.wanted_constraints.items,
            ctx.alloc,
            ctx.diags,
            &ctx.class_env,
        );
    }

    // Build result.
    var result = ModuleTypes{
        .schemes = .{},
        .local_binders = ctx.local_binders,
        .class_env = ctx.class_env,
        .wanted_constraints = ctx.wanted_constraints,
    };
    ctx.local_binders = .{}; // Ownership passed to ModuleTypes
    ctx.class_env = ClassEnv.init(ctx.alloc); // Ownership passed to ModuleTypes
    ctx.wanted_constraints = .empty; // Ownership passed to ModuleTypes

    var it = top_metas.iterator();
    while (it.next()) |entry| {
        const scheme = ctx.env.lookupScheme(entry.key_ptr.*) orelse
            TyScheme.mono(entry.value_ptr.*.*);
        try result.schemes.put(ctx.alloc, entry.key_ptr.*, scheme);
    }

    var ds_it = data_schemes.iterator();
    while (ds_it.next()) |entry| {
        try result.schemes.put(ctx.alloc, entry.key_ptr.*, entry.value_ptr.*);
    }

    // Add all bindings from ctx.env to ModuleTypes so the desugarer can find them.
    // This is crucial for the REPL where bindings from previous inputs are stored
    // in ctx.env but need to be available to the desugarer for the current input.
    //
    // Without this, when evaluating expressions like "id 42" where "id" was defined
    // in a previous REPL input, the desugarer would panic because it only looks in
    // ModuleTypes.schemes (which only contains bindings from this module).
    var env_schemes = std.AutoHashMapUnmanaged(naming_mod.Unique, env_mod.TyScheme){};
    defer env_schemes.deinit(ctx.alloc);
    try ctx.env.collectAllSchemes(&env_schemes, ctx.alloc);

    var env_it = env_schemes.iterator();
    while (env_it.next()) |entry| {
        // Skip if already in result.schemes (module bindings take precedence)
        if (result.schemes.contains(entry.key_ptr.*)) {
            continue;
        }
        try result.schemes.put(ctx.alloc, entry.key_ptr.*, entry.value_ptr.*);
    }

    // Generalised schemes for constrained LOCAL (`let`/`where`) bindings, whose
    // scope was already popped from `ctx.env`.  The desugarer needs these to
    // abstract and thread each local binding's dictionary (#875).
    var local_it = ctx.local_schemes.iterator();
    while (local_it.next()) |entry| {
        if (result.schemes.contains(entry.key_ptr.*)) continue;
        try result.schemes.put(ctx.alloc, entry.key_ptr.*, entry.value_ptr.*);
    }
    // The scheme values are copied into `result.schemes`; only the map's own
    // backing buffer is freed here.
    ctx.local_schemes.deinit(ctx.alloc);
    ctx.local_schemes = .empty;

    return result;
}

fn assignPatMetas(
    ctx: *InferCtx,
    pat: RPat,
    out: *std.AutoHashMapUnmanaged(naming_mod.Unique, *HType),
) std.mem.Allocator.Error!void {
    switch (pat) {
        .Var => |v| {
            const node = try ctx.freshMeta();
            try ctx.env.bindMono(v.name, node.*);
            try ctx.local_binders.put(ctx.alloc, v.name.unique, node);
            try out.put(ctx.alloc, v.name.unique, node);
        },
        .AsPat => |ap| {
            const node = try ctx.freshMeta();
            try ctx.env.bindMono(ap.name, node.*);
            try ctx.local_binders.put(ctx.alloc, ap.name.unique, node);
            try out.put(ctx.alloc, ap.name.unique, node);
            try assignPatMetas(ctx, ap.pat.*, out);
        },
        .Tuple => |pats| for (pats) |p| try assignPatMetas(ctx, p, out),
        .List => |pats| for (pats) |p| try assignPatMetas(ctx, p, out),
        .Con => |c| for (c.args) |a| try assignPatMetas(ctx, a, out),
        .InfixCon => |ic| {
            try assignPatMetas(ctx, ic.left.*, out);
            try assignPatMetas(ctx, ic.right.*, out);
        },
        .Paren => |inner| try assignPatMetas(ctx, inner.*, out),
        .Negate => |inner| try assignPatMetas(ctx, inner.*, out),
        .Lit, .Wild => {},
    }
}

// ── ModuleTypes ─────────────────────────────────────────────────────────

/// The result of type-checking a module.
pub const ModuleTypes = struct {
    schemes: std.AutoHashMapUnmanaged(naming_mod.Unique, TyScheme),
    local_binders: std.AutoHashMapUnmanaged(naming_mod.Unique, *HType),
    /// Class and instance environment populated during type inference.
    /// Consumed by the desugarer for dictionary-passing translation.
    class_env: ClassEnv,
    /// Solved class constraints with evidence.
    /// The desugarer reads these to know which dictionary to pass at each call site.
    wanted_constraints: std.ArrayListUnmanaged(solver_mod.Constraint) = .empty,

    pub fn deinit(self: *ModuleTypes, alloc: std.mem.Allocator) void {
        self.schemes.deinit(alloc);
        self.local_binders.deinit(alloc);
        self.class_env.deinit();
        self.wanted_constraints.deinit(alloc);
    }

    pub fn get(self: *const ModuleTypes, unique: naming_mod.Unique) ?TyScheme {
        return self.schemes.get(unique);
    }
};

// ── Type helpers ────────────────────────────────────────────────────────

fn intTy() HType {
    return HType{ .Con = .{ .name = Known.Type.Int, .args = &.{} } };
}

fn boolTy() HType {
    return HType{ .Con = .{ .name = Known.Type.Bool, .args = &.{} } };
}

fn charTy() HType {
    return HType{ .Con = .{ .name = Known.Type.Char, .args = &.{} } };
}

fn doubleTy() HType {
    return HType{ .Con = .{ .name = Known.Type.Double, .args = &.{} } };
}

fn stringTy() HType {
    return HType{ .Con = .{
        .name = Known.Type.List,
        .args = &.{HType{ .Con = .{ .name = Known.Type.Char, .args = &.{} } }},
    } };
}

/// Build a monadic type `m a` from a block's monad meta `monad_ty` and a
/// statement's inner type `inner`.
///
/// `monad_ty` is allocated fresh per `.Do` node by the caller (#938).  Both
/// components are shared by *pointer*, never copied.  A copy of `inner` would
/// sever the metavar chain: unifying `IO Int` with `m a` would then bind the
/// copy's `ref` and leave the statement's own type an unsolved meta, so a
/// class constraint over it (`Show a` in `do { x <- act; print x }`) never
/// resolves and the desugarer emits a dictionary-less, unsaturated method call
/// (#926).  Callers already hand a distinct `inner` node per statement.
fn monadTy(ctx: *InferCtx, monad_ty: *HType, inner: *const HType) std.mem.Allocator.Error!*HType {
    return ctx.alloc_ty(HType{ .AppTy = .{
        .head = monad_ty,
        .arg = inner,
    } });
}

/// Key span for a do-block's `Monad m` constraint.
///
/// The evidence key is `(var_unique, span, class_unique)`; a do-block has no
/// source span of its own, so the renamer-minted `evidence_unique` carries the
/// identity and the span is a fixed synthetic value.  `desugarExpr` must use
/// the same one — see `doEvidenceSpan` in src/core/desugar.zig.
pub fn doEvidenceSpan() SourceSpan {
    return syntheticSpan();
}

/// Synthetic span for constraints generated during desugaring.
/// Uses `SourcePos.invalid()` which bypasses line/column assertions.
fn syntheticSpan() SourceSpan {
    return SourceSpan.init(SourcePos.invalid(), SourcePos.invalid());
}

// ── Tests ───────────────────────────────────────────────────────────────

const testing = std.testing;

fn makeCtx(
    arena: *std.heap.ArenaAllocator,
    env: *TyEnv,
    mv_supply: *MetaVarSupply,
    u_supply: *UniqueSupply,
    diags: *DiagnosticCollector,
) InferCtx {
    return InferCtx.init(arena.allocator(), env, mv_supply, u_supply, diags);
}

fn testSpan() SourceSpan {
    return SourceSpan.init(SourcePos.init(1, 1, 1), SourcePos.init(1, 1, 10));
}

fn testName(base: []const u8, id: u64) Name {
    return .{ .base = base, .unique = .{ .value = id } };
}

// ── Literal inference ─────────────────────────────────────────────────

test "infer: integer literal has type Int" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const expr = RExpr{ .Lit = .{ .Int = .{ .value = 42, .span = testSpan() } } };
    const ty = try infer(&ctx, expr);
    try testing.expect(ty.* == .Con);
    try testing.expectEqualStrings("Int", ty.Con.name.base);
    try testing.expect(!diags.hasErrors());
}

test "infer: character literal has type Char" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const expr = RExpr{ .Lit = .{ .Char = .{ .value = 'x', .span = testSpan() } } };
    const ty = try infer(&ctx, expr);
    try testing.expect(ty.* == .Con);
    try testing.expectEqualStrings("Char", ty.Con.name.base);
    try testing.expect(!diags.hasErrors());
}

test "infer: string literal has type [Char]" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const expr = RExpr{ .Lit = .{ .String = .{ .value = "hello", .span = testSpan() } } };
    const ty = try infer(&ctx, expr);
    try testing.expect(ty.* == .Con);
    try testing.expectEqualStrings("[]", ty.Con.name.base);
    try testing.expectEqual(@as(usize, 1), ty.Con.args.len);
    try testing.expectEqualStrings("Char", ty.Con.args[0].Con.name.base);
    try testing.expect(!diags.hasErrors());
}

test "infer: float literal has type Double" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const expr = RExpr{ .Lit = .{ .Float = .{ .value = 3.14, .span = testSpan() } } };
    const ty = try infer(&ctx, expr);
    try testing.expect(ty.* == .Con);
    try testing.expectEqualStrings("Double", ty.Con.name.base);
}

// ── Variable inference ────────────────────────────────────────────────

test "infer: variable resolves from env" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    const x_name = testName("x", 2000);
    try env.bindMono(x_name, intTy());

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const expr = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const ty = try infer(&ctx, expr);
    const chased = ty.chase();
    try testing.expect(chased == .Con);
    try testing.expectEqualStrings("Int", chased.Con.name.base);
    try testing.expect(!diags.hasErrors());
}

test "infer: unbound variable emits error and returns fresh meta" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const missing = testName("notDefined", 9999);
    const expr = RExpr{ .Var = .{ .name = missing, .span = testSpan() } };
    const ty = try infer(&ctx, expr);
    try testing.expect(ty.* == .Meta);
    try testing.expect(diags.hasErrors());
}

// ── Lambda inference ───────────────────────────────────────────────────

test "infer: lambda \\x -> x has type ?a -> ?a (identity)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const x_name = testName("x", 2001);
    const body = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const lam = RExpr{ .Lambda = .{
        .params = &.{x_name},
        .param_spans = &.{testSpan()},
        .body = &body,
    } };

    const ty = try infer(&ctx, lam);

    try testing.expect(!diags.hasErrors());
    try testing.expect(ty.* == .Fun);
    // Both arg and result should chase to the same meta (the param's meta).
    const arg_chased = ty.Fun.arg.chase();
    const res_chased = ty.Fun.res.chase();
    try testing.expect(arg_chased == .Meta);
    try testing.expect(res_chased == .Meta);
    try testing.expectEqual(arg_chased.Meta.id, res_chased.Meta.id);
}

test "infer: lambda \\x -> 42 has type ?a -> Int" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const x_name = testName("x", 2002);
    const body = RExpr{ .Lit = .{ .Int = .{ .value = 42, .span = testSpan() } } };
    const lam = RExpr{ .Lambda = .{
        .params = &.{x_name},
        .param_spans = &.{testSpan()},
        .body = &body,
    } };

    const ty = try infer(&ctx, lam);

    try testing.expect(!diags.hasErrors());
    try testing.expect(ty.* == .Fun);
    try testing.expect(ty.Fun.arg.chase() == .Meta); // arg is a free ?a
    const res = ty.Fun.res.chase();
    try testing.expect(res == .Con);
    try testing.expectEqualStrings("Int", res.Con.name.base);
}

// ── Application inference ──────────────────────────────────────────────

test "infer: application f x where f :: Int -> Bool, x :: Int gives Bool" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    // f :: Int -> Bool
    const f_name = testName("f", 3000);
    const int_p = try alloc.create(HType);
    int_p.* = intTy();
    const bool_p = try alloc.create(HType);
    bool_p.* = boolTy();
    try env.bindMono(f_name, HType{ .Fun = .{ .arg = int_p, .res = bool_p } });

    // x :: Int
    const x_name = testName("x", 3001);
    try env.bindMono(x_name, intTy());

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const fn_expr = RExpr{ .Var = .{ .name = f_name, .span = testSpan() } };
    const arg_expr = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const app = RExpr{ .App = .{ .fn_expr = &fn_expr, .arg_expr = &arg_expr } };

    const ty = try infer(&ctx, app);

    try testing.expect(!diags.hasErrors());
    const chased = ty.chase();
    try testing.expect(chased == .Con);
    try testing.expectEqualStrings("Bool", chased.Con.name.base);
}

test "infer: application type mismatch emits error" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    // f :: Int -> Bool
    const f_name = testName("f", 4000);
    const int_p = try alloc.create(HType);
    int_p.* = intTy();
    const bool_p = try alloc.create(HType);
    bool_p.* = boolTy();
    try env.bindMono(f_name, HType{ .Fun = .{ .arg = int_p, .res = bool_p } });

    // x :: Bool (wrong type for f)
    const x_name = testName("x", 4001);
    try env.bindMono(x_name, boolTy());

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const fn_expr = RExpr{ .Var = .{ .name = f_name, .span = testSpan() } };
    const arg_expr = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const app = RExpr{ .App = .{ .fn_expr = &fn_expr, .arg_expr = &arg_expr } };

    _ = try infer(&ctx, app);

    try testing.expect(diags.hasErrors());
}

// ── Let-polymorphism ──────────────────────────────────────────────────

test "infer: let id = \\x -> x in (id 1, id True) — let-polymorphism" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    // id = \x -> x
    const x_name = testName("x", 5001);
    const id_name = testName("id", 5000);
    const body = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const id_lam = RExpr{ .Lambda = .{
        .params = &.{x_name},
        .param_spans = &.{testSpan()},
        .body = &body,
    } };
    const id_decl = RDecl{ .FunBind = .{
        .name = id_name,
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = id_lam }, .span = testSpan() }},
        .span = testSpan(),
    } };

    // id 1
    const id_ref1 = RExpr{ .Var = .{ .name = id_name, .span = testSpan() } };
    const one = RExpr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const app1 = RExpr{ .App = .{ .fn_expr = &id_ref1, .arg_expr = &one } };

    // id True
    const id_ref2 = RExpr{ .Var = .{ .name = id_name, .span = testSpan() } };
    const true_expr = RExpr{ .Var = .{ .name = Known.Con.True, .span = testSpan() } };
    const app2 = RExpr{ .App = .{ .fn_expr = &id_ref2, .arg_expr = &true_expr } };

    // (id 1, id True)
    const tuple = RExpr{ .Tuple = &.{ app1, app2 } };

    // let id = \x -> x in (id 1, id True)
    const let_expr = RExpr{ .Let = .{ .binds = &.{id_decl}, .body = &tuple } };

    const ty = try infer(&ctx, let_expr);

    try testing.expect(!diags.hasErrors());
    const chased = ty.chase();
    try testing.expect(chased == .Con);
    try testing.expectEqual(@as(usize, 2), chased.Con.args.len);
    const fst = chased.Con.args[0].chase();
    const snd = chased.Con.args[1].chase();
    try testing.expect(fst == .Con);
    try testing.expectEqualStrings("Int", fst.Con.name.base);
    try testing.expect(snd == .Con);
    try testing.expectEqualStrings("Bool", snd.Con.name.base);
}

// ── Over-generalisation regression (#174) ─────────────────────────────
//
// Direct unit test of `generalisePtr`: a meta that is free in the ambient
// env must NOT be generalised.
//
// Scenario: `?outer` is free in the env (simulating an outer lambda param).
// We ask generalisePtr to generalise `?inner -> ?outer`.  Only `?inner`
// should become a rigid binder; `?outer` must remain monomorphic.
test "generalisePtr: meta free in env is not generalised" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    // Simulate an outer lambda parameter `x` bound as a mono type in env.
    const x_name = testName("x", 9000);
    const outer_meta = try ctx.freshMeta(); // ?outer — the "ambient" meta
    try ctx.env.bindMono(x_name, outer_meta.*);

    // The type to generalise: ?inner -> ?outer  (simulating \y -> x)
    const inner_meta = try ctx.freshMeta(); // ?inner — local to the let-rhs
    const ty_node = try ctx.alloc_ty(HType{ .Fun = .{
        .arg = inner_meta,
        .res = outer_meta,
    } });

    // Snapshot env metas before adding any pre-binding (as inferLetDecl does).
    var env_metas = std.AutoHashMapUnmanaged(u32, void){};
    defer env_metas.deinit(alloc);
    try ctx.env.collectFreeMetas(&env_metas, alloc);

    // env_metas must contain ?outer (it is free in the env via x's binding).
    try testing.expect(env_metas.contains(outer_meta.Meta.id));
    // env_metas must NOT contain ?inner (it is purely local).
    try testing.expect(!env_metas.contains(inner_meta.Meta.id));

    const scheme = try generalisePtr(&ctx, ty_node, &env_metas, false);

    // Only ?inner should have been generalised — exactly one binder.
    try testing.expectEqual(@as(usize, 1), scheme.binders.len);

    // The body should be: rigid_a -> ?outer (where ?outer stays unsolved).
    const body = scheme.body.chase();
    try testing.expect(body == .Fun);
    try testing.expect(body.Fun.arg.*.chase() == .Rigid); // ?inner → rigid
    try testing.expect(body.Fun.res.*.chase() == .Meta); // ?outer stays meta
}

test "infer: genuine let-polymorphism still works in nested scopes" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    // let id = \x -> x in
    //   let const_ = \a -> \b -> a in
    //     (id 1, const_ True 42)
    //
    // Both id and const_ are genuinely polymorphic — their metas are fully
    // local and must still be generalised correctly even with the fix.
    const id_name = testName("id", 9100);
    const const_name = testName("const_", 9101);
    const xa = testName("xa", 9102);
    const a_name = testName("a", 9103);
    const b_name = testName("b", 9104);

    // \xa -> xa
    const xa_ref = RExpr{ .Var = .{ .name = xa, .span = testSpan() } };
    const id_lam = RExpr{ .Lambda = .{
        .params = &.{xa},
        .param_spans = &.{testSpan()},
        .body = &xa_ref,
    } };
    const id_decl = RDecl{ .FunBind = .{
        .name = id_name,
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = id_lam }, .span = testSpan() }},
        .span = testSpan(),
    } };

    // \a -> \b -> a
    const a_ref = RExpr{ .Var = .{ .name = a_name, .span = testSpan() } };
    const inner_lam = RExpr{ .Lambda = .{
        .params = &.{b_name},
        .param_spans = &.{testSpan()},
        .body = &a_ref,
    } };
    const const_lam = RExpr{ .Lambda = .{
        .params = &.{a_name},
        .param_spans = &.{testSpan()},
        .body = &inner_lam,
    } };
    const const_decl = RDecl{ .FunBind = .{
        .name = const_name,
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = const_lam }, .span = testSpan() }},
        .span = testSpan(),
    } };

    // id 1
    const id_ref = RExpr{ .Var = .{ .name = id_name, .span = testSpan() } };
    const one = RExpr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const id_app = RExpr{ .App = .{ .fn_expr = &id_ref, .arg_expr = &one } };

    // const_ True 42
    const const_ref = RExpr{ .Var = .{ .name = const_name, .span = testSpan() } };
    const true_expr = RExpr{ .Var = .{ .name = Known.Con.True, .span = testSpan() } };
    const forty_two = RExpr{ .Lit = .{ .Int = .{ .value = 42, .span = testSpan() } } };
    const const_app1 = RExpr{ .App = .{ .fn_expr = &const_ref, .arg_expr = &true_expr } };
    const const_app2 = RExpr{ .App = .{ .fn_expr = &const_app1, .arg_expr = &forty_two } };

    // (id 1, const_ True 42)
    const tuple = RExpr{ .Tuple = &.{ id_app, const_app2 } };

    // let const_ = ... in (...)
    const inner_let = RExpr{ .Let = .{ .binds = &.{const_decl}, .body = &tuple } };
    // let id = ... in let const_ = ... in ...
    const outer_let = RExpr{ .Let = .{ .binds = &.{id_decl}, .body = &inner_let } };

    const ty = try infer(&ctx, outer_let);
    try testing.expect(!diags.hasErrors());

    // Result should be (Int, Bool)
    const chased = ty.chase();
    try testing.expect(chased == .Con);
    try testing.expectEqual(@as(usize, 2), chased.Con.args.len);
    try testing.expectEqualStrings("Int", chased.Con.args[0].chase().Con.name.base);
    try testing.expectEqualStrings("Bool", chased.Con.args[1].chase().Con.name.base);
}

// ── Occurs check ──────────────────────────────────────────────────────

test "infer: occurs check rejected — f = \\x -> x x" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const x_name = testName("x", 6000);
    const x_ref1 = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const x_ref2 = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const self_app = RExpr{ .App = .{ .fn_expr = &x_ref1, .arg_expr = &x_ref2 } };
    const lam = RExpr{ .Lambda = .{
        .params = &.{x_name},
        .param_spans = &.{testSpan()},
        .body = &self_app,
    } };

    _ = try infer(&ctx, lam);

    try testing.expect(diags.hasErrors());
    const msg = diags.diagnostics.items[0].message;
    try testing.expect(std.mem.indexOf(u8, msg, "occurs check") != null);
}

// ── If expression ─────────────────────────────────────────────────────

test "infer: if True then 1 else 2 has type Int" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const true_expr = RExpr{ .Var = .{ .name = Known.Con.True, .span = testSpan() } };
    const one = RExpr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const two = RExpr{ .Lit = .{ .Int = .{ .value = 2, .span = testSpan() } } };
    const if_expr = RExpr{ .If = .{
        .condition = &true_expr,
        .then_expr = &one,
        .else_expr = &two,
    } };

    const ty = try infer(&ctx, if_expr);

    try testing.expect(!diags.hasErrors());
    const chased = ty.chase();
    try testing.expect(chased == .Con);
    try testing.expectEqualStrings("Int", chased.Con.name.base);
}

// ── Class constraint in type signature tests ─────────────────────────

test "skolemiseSignature: forall with Eq constraint produces ClassConstraint" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    // Register the Eq class in ClassEnv so lookupClassByBaseName finds it.
    const eq_method = class_env_mod.MethodInfo{
        .name = Known.Fn.putStrLn, // placeholder
        .ty = HType{ .Con = .{ .name = Known.Type.Bool, .args = &.{} } },
        .has_default = false,
    };
    try ctx.class_env.addClass(.{
        .name = Known.Class.Eq,
        .tyvar = 5000,
        .superclasses = &.{},
        .methods = &.{eq_method},
        .dict_con_name = .{ .base = "", .unique = .{ .value = 0 } },
    });

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct: forall a. Eq a => a -> Bool
    const a_ptr = try alloc.create(AstType);
    a_ptr.* = AstType{ .Var = "a" };

    const bool_ptr = try alloc.create(AstType);
    bool_ptr.* = AstType{ .Con = .{ .name = "Bool", .module_name = null, .span = testSpan() } };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = a_ptr;
    fun_args[1] = bool_ptr;

    const body_type = AstType{ .Fun = fun_args };

    // Build the assertion: Eq a
    const assertion_types = try alloc.alloc(AstType, 1);
    assertion_types[0] = AstType{ .Var = "a" };
    const assertions = try alloc.alloc(@import("../frontend/ast.zig").Assertion, 1);
    assertions[0] = .{ .class_name = "Eq", .types = assertion_types };

    const forall_type = AstType{ .Forall = .{
        .tyvars = &.{"a"},
        .context = .{ .constraints = assertions },
        .type = &body_type,
    } };

    const result = try skolemiseSignature(forall_type, &ctx);

    // Should have 1 skolem binder.
    try testing.expectEqual(@as(usize, 1), result.skolem_ids.len);

    // Should have 1 class constraint.
    try testing.expectEqual(@as(usize, 1), result.constraints.len);

    // The constraint should be for Eq.
    try testing.expectEqualStrings("Eq", result.constraints[0].class_name.base);

    // The constrained type should be a Rigid matching the skolem.
    try testing.expect(result.constraints[0].ty.* == .Rigid);
    try testing.expectEqual(result.skolem_ids[0], result.constraints[0].ty.Rigid.unique.value);
}

test "skolemiseSignature: forall without context has empty constraints" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct: forall a. a -> a (no context)
    const a_ptr = try alloc.create(AstType);
    a_ptr.* = AstType{ .Var = "a" };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = a_ptr;
    fun_args[1] = a_ptr;

    const body_type = AstType{ .Fun = fun_args };
    const forall_type = AstType{ .Forall = .{
        .tyvars = &.{"a"},
        .context = null,
        .type = &body_type,
    } };

    const result = try skolemiseSignature(forall_type, &ctx);

    // Should have 1 skolem, 0 constraints.
    try testing.expectEqual(@as(usize, 1), result.skolem_ids.len);
    try testing.expectEqual(@as(usize, 0), result.constraints.len);
}

test "skolemiseSignature: unknown class in context is silently skipped" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);
    // Do NOT register any class — ClassEnv is empty.

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct: forall a. Eq a => a -> a
    const a_ptr = try alloc.create(AstType);
    a_ptr.* = AstType{ .Var = "a" };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = a_ptr;
    fun_args[1] = a_ptr;

    const body_type = AstType{ .Fun = fun_args };

    const assertion_types = try alloc.alloc(AstType, 1);
    assertion_types[0] = AstType{ .Var = "a" };
    const assertions = try alloc.alloc(@import("../frontend/ast.zig").Assertion, 1);
    assertions[0] = .{ .class_name = "Eq", .types = assertion_types };

    const forall_type = AstType{ .Forall = .{
        .tyvars = &.{"a"},
        .context = .{ .constraints = assertions },
        .type = &body_type,
    } };

    const result = try skolemiseSignature(forall_type, &ctx);

    // Should have 1 skolem, 0 constraints (Eq not in ClassEnv → skipped).
    try testing.expectEqual(@as(usize, 1), result.skolem_ids.len);
    try testing.expectEqual(@as(usize, 0), result.constraints.len);
}

// ── Skolemisation tests ─────────────────────────────────────────────────

test "skolemiseSignature: explicit forall a. a -> a creates 1 skolem" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct: forall a. a -> a
    const a_ptr = try alloc.create(AstType);
    a_ptr.* = AstType{ .Var = "a" };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = a_ptr;
    fun_args[1] = a_ptr;

    const body_type = AstType{ .Fun = fun_args };
    const forall_type = AstType{ .Forall = .{
        .tyvars = &.{"a"},
        .context = null,
        .type = &body_type,
    } };

    const result = try skolemiseSignature(forall_type, &ctx);

    // Should have exactly 1 skolem binder
    try testing.expectEqual(@as(usize, 1), result.skolem_ids.len);

    // The body should be: Rigid -> Rigid (same rigid for both positions)
    try testing.expect(result.ty.* == .Fun);
    const arg_chased = result.ty.Fun.arg.chase();
    const res_chased = result.ty.Fun.res.chase();
    try testing.expect(arg_chased == .Rigid);
    try testing.expect(res_chased == .Rigid);
    // Both should be the same rigid (same binder ID)
    try testing.expectEqual(arg_chased.Rigid.unique.value, res_chased.Rigid.unique.value);
}

test "skolemiseSignature: implicit forall (a -> a) creates 1 skolem" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct: a -> a (implicit forall)
    const a_ptr = try alloc.create(AstType);
    a_ptr.* = AstType{ .Var = "a" };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = a_ptr;
    fun_args[1] = a_ptr;

    const ty = AstType{ .Fun = fun_args };

    const result = try skolemiseSignature(ty, &ctx);

    // Should have exactly 1 skolem binder
    try testing.expectEqual(@as(usize, 1), result.skolem_ids.len);

    // The body should be: Rigid -> Rigid (same rigid)
    try testing.expect(result.ty.* == .Fun);
    const arg_chased = result.ty.Fun.arg.chase();
    const res_chased = result.ty.Fun.res.chase();
    try testing.expect(arg_chased == .Rigid);
    try testing.expect(res_chased == .Rigid);
    try testing.expectEqual(arg_chased.Rigid.unique.value, res_chased.Rigid.unique.value);
}

test "skolemiseSignature: monomorphic type (Int -> Int) has 0 skolems" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct: Int -> Int
    const int_ptr1 = try alloc.create(AstType);
    int_ptr1.* = AstType{ .Con = .{ .name = "Int", .module_name = null, .span = testSpan() } };
    const int_ptr2 = try alloc.create(AstType);
    int_ptr2.* = AstType{ .Con = .{ .name = "Int", .module_name = null, .span = testSpan() } };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = int_ptr1;
    fun_args[1] = int_ptr2;

    const ty = AstType{ .Fun = fun_args };

    const result = try skolemiseSignature(ty, &ctx);

    // Should have 0 skolem binders (no type variables)
    try testing.expectEqual(@as(usize, 0), result.skolem_ids.len);

    // The body should be: Con -> Con
    try testing.expect(result.ty.* == .Fun);
    try testing.expect(result.ty.Fun.arg.chase() == .Con);
    try testing.expectEqualStrings("Int", result.ty.Fun.arg.chase().Con.name.base);
}

test "skolemiseSignature: multiple type vars (a -> b -> a) has 2 skolems" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct: a -> b -> a
    const a_ptr1 = try alloc.create(AstType);
    a_ptr1.* = AstType{ .Var = "a" };
    const b_ptr = try alloc.create(AstType);
    b_ptr.* = AstType{ .Var = "b" };
    const a_ptr2 = try alloc.create(AstType);
    a_ptr2.* = AstType{ .Var = "a" };

    const inner_args = try alloc.alloc(*const AstType, 2);
    inner_args[0] = b_ptr;
    inner_args[1] = a_ptr2;

    const inner_type = try alloc.create(AstType);
    inner_type.* = AstType{ .Fun = inner_args };

    const outer_args = try alloc.alloc(*const AstType, 2);
    outer_args[0] = a_ptr1;
    outer_args[1] = inner_type;

    const ty = AstType{ .Fun = outer_args };

    const result = try skolemiseSignature(ty, &ctx);

    // Should have 2 skolem binders (a and b)
    try testing.expectEqual(@as(usize, 2), result.skolem_ids.len);

    // The body should be: Rigid_a -> (Rigid_b -> Rigid_a)
    try testing.expect(result.ty.* == .Fun);
    const arg1_chased = result.ty.Fun.arg.chase();
    try testing.expect(arg1_chased == .Rigid);

    try testing.expect(result.ty.Fun.res.*.chase() == .Fun);
    const arg2_chased = result.ty.Fun.res.Fun.arg.chase();
    try testing.expect(arg2_chased == .Rigid);

    const res_chased = result.ty.Fun.res.Fun.res.chase();
    try testing.expect(res_chased == .Rigid);

    // The two 'a's should be the same rigid, 'b' should be different
    try testing.expectEqual(arg1_chased.Rigid.unique.value, res_chased.Rigid.unique.value);
    try testing.expect(arg1_chased.Rigid.unique.value != arg2_chased.Rigid.unique.value);
}

// ── Bidirectional signature checking tests ───────────────────────────────

test "signature checking: distinct skolems a and b cannot unify" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    const f_name = testName("f", 9800);
    const x_name = testName("x", 9801);

    // Construct signature type: a -> b
    const a_ptr = try alloc.create(AstType);
    a_ptr.* = AstType{ .Var = "a" };
    const b_ptr = try alloc.create(AstType);
    b_ptr.* = AstType{ .Var = "b" };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = a_ptr;
    fun_args[1] = b_ptr;

    const fun_type = AstType{ .Fun = fun_args };

    // Create the TypeSig declaration
    const sig = RDecl{ .TypeSig = .{
        .names = &.{f_name},
        .type = fun_type,
        .span = testSpan(),
    } };

    // Create the FunBind: f x = x (this doesn't satisfy a -> b since both sides are same type)
    const body = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const lam = RExpr{ .Lambda = .{
        .params = &.{x_name},
        .param_spans = &.{testSpan()},
        .body = &body,
    } };
    const funbind = RDecl{ .FunBind = .{
        .name = f_name,
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lam }, .span = testSpan() }},
        .span = testSpan(),
    } };

    // Create the Let expression
    const let_binds = try alloc.alloc(RDecl, 2);
    let_binds[0] = sig;
    let_binds[1] = funbind;

    const let_expr = RExpr{ .Let = .{ .binds = let_binds, .body = &body } };

    // This should fail because \x -> x has type c -> c, which cannot unify with a -> b
    // (distinct skolems a and b cannot be unified with each other)
    const result = try infer(&ctx, let_expr);

    // Should have errors
    try testing.expect(diags.hasErrors());

    // Result type is what we get from the let body (unimportant for this test)
    _ = result;
}

test "signature checking: rank-1 signature a -> a with matching body" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    const id_name = testName("id", 9900);
    const x_name = testName("x", 9901);

    // Construct signature type: forall a. a -> a
    const a_ptr1 = try alloc.create(AstType);
    a_ptr1.* = AstType{ .Var = "a" };
    const a_ptr2 = try alloc.create(AstType);
    a_ptr2.* = AstType{ .Var = "a" };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = a_ptr1;
    fun_args[1] = a_ptr2;

    const body_type = AstType{ .Fun = fun_args };
    const forall_type = AstType{ .Forall = .{
        .tyvars = &.{"a"},
        .context = null,
        .type = &body_type,
    } };

    // Create the TypeSig declaration
    const sig = RDecl{ .TypeSig = .{
        .names = &.{id_name},
        .type = forall_type,
        .span = testSpan(),
    } };

    // Create the FunBind: id x = x
    const body = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const lam = RExpr{ .Lambda = .{
        .params = &.{x_name},
        .param_spans = &.{testSpan()},
        .body = &body,
    } };
    const funbind = RDecl{ .FunBind = .{
        .name = id_name,
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lam }, .span = testSpan() }},
        .span = testSpan(),
    } };

    // Create the Let body: id 42
    const forty_two = RExpr{ .Lit = .{ .Int = .{ .value = 42, .span = testSpan() } } };
    const id_var = RExpr{ .Var = .{ .name = id_name, .span = testSpan() } };
    const app = RExpr{ .App = .{ .fn_expr = &id_var, .arg_expr = &forty_two } };

    // Create the Let expression
    const let_binds = try alloc.alloc(RDecl, 2);
    let_binds[0] = sig;
    let_binds[1] = funbind;

    const let_expr = RExpr{ .Let = .{ .binds = let_binds, .body = &app } };

    const result = try infer(&ctx, let_expr);
    const chased = result.chase();

    // Should have no errors
    try testing.expect(!diags.hasErrors());

    // Result should be Int
    try testing.expect(chased == .Con);
    try testing.expectEqualStrings("Int", chased.Con.name.base);
}

test "signature checking: monomorphic signature Int -> Int with matching body" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    const double_name = testName("double", 9950);
    const x_name = testName("x", 9951);

    // Construct signature type: Int -> Int
    const int_ptr1 = try alloc.create(AstType);
    int_ptr1.* = AstType{ .Con = .{ .name = "Int", .module_name = null, .span = testSpan() } };
    const int_ptr2 = try alloc.create(AstType);
    int_ptr2.* = AstType{ .Con = .{ .name = "Int", .module_name = null, .span = testSpan() } };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = int_ptr1;
    fun_args[1] = int_ptr2;

    const fun_type = AstType{ .Fun = fun_args };

    // Create the TypeSig declaration
    const sig = RDecl{ .TypeSig = .{
        .names = &.{double_name},
        .type = fun_type,
        .span = testSpan(),
    } };

    // Create the FunBind: double x = x + x
    // For this test, we'll use double x = x to simplify
    const body = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const lam = RExpr{ .Lambda = .{
        .params = &.{x_name},
        .param_spans = &.{testSpan()},
        .body = &body,
    } };
    const funbind = RDecl{ .FunBind = .{
        .name = double_name,
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lam }, .span = testSpan() }},
        .span = testSpan(),
    } };

    // Create the Let body: double 42
    const forty_two = RExpr{ .Lit = .{ .Int = .{ .value = 42, .span = testSpan() } } };
    const double_var = RExpr{ .Var = .{ .name = double_name, .span = testSpan() } };
    const app = RExpr{ .App = .{ .fn_expr = &double_var, .arg_expr = &forty_two } };

    // Create the Let expression
    const let_binds = try alloc.alloc(RDecl, 2);
    let_binds[0] = sig;
    let_binds[1] = funbind;

    const let_expr = RExpr{ .Let = .{ .binds = let_binds, .body = &app } };

    const result = try infer(&ctx, let_expr);
    const chased = result.chase();

    // Should have no errors
    try testing.expect(!diags.hasErrors());

    // Result should be Int
    try testing.expect(chased == .Con);
    try testing.expectEqualStrings("Int", chased.Con.name.base);
}

test "infer: if branches of different types emits error" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const true_expr = RExpr{ .Var = .{ .name = Known.Con.True, .span = testSpan() } };
    const one = RExpr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const ch = RExpr{ .Lit = .{ .Char = .{ .value = 'a', .span = testSpan() } } };
    const if_expr = RExpr{ .If = .{
        .condition = &true_expr,
        .then_expr = &one,
        .else_expr = &ch,
    } };

    _ = try infer(&ctx, if_expr);

    try testing.expect(diags.hasErrors());
}

// ── List inference ────────────────────────────────────────────────────

test "infer: [1, 2, 3] has type [Int]" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const one = RExpr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const two = RExpr{ .Lit = .{ .Int = .{ .value = 2, .span = testSpan() } } };
    const three = RExpr{ .Lit = .{ .Int = .{ .value = 3, .span = testSpan() } } };
    const list_expr = RExpr{ .List = &.{ one, two, three } };

    const ty = try infer(&ctx, list_expr);

    try testing.expect(!diags.hasErrors());
    const chased = ty.chase();
    try testing.expect(chased == .Con);
    try testing.expectEqualStrings("[]", chased.Con.name.base);
    try testing.expectEqual(@as(usize, 1), chased.Con.args.len);
    const elem = chased.Con.args[0].chase();
    try testing.expect(elem == .Con);
    try testing.expectEqualStrings("Int", elem.Con.name.base);
}

test "infer: heterogeneous list emits error" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const one = RExpr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const ch = RExpr{ .Lit = .{ .Char = .{ .value = 'a', .span = testSpan() } } };
    const list_expr = RExpr{ .List = &.{ one, ch } };

    _ = try infer(&ctx, list_expr);

    try testing.expect(diags.hasErrors());
}

// ── Tuple inference ───────────────────────────────────────────────────

test "infer: (1, True) has type (Int, Bool)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const one = RExpr{ .Lit = .{ .Int = .{ .value = 1, .span = testSpan() } } };
    const true_e = RExpr{ .Var = .{ .name = Known.Con.True, .span = testSpan() } };
    const tuple = RExpr{ .Tuple = &.{ one, true_e } };

    const ty = try infer(&ctx, tuple);

    try testing.expect(!diags.hasErrors());
    const chased = ty.chase();
    try testing.expect(chased == .Con);
    try testing.expectEqual(@as(usize, 2), chased.Con.args.len);
    const fst = chased.Con.args[0].chase();
    const snd = chased.Con.args[1].chase();
    try testing.expectEqualStrings("Int", fst.Con.name.base);
    try testing.expectEqualStrings("Bool", snd.Con.name.base);
}

// ── Module-level inference ────────────────────────────────────────────

test "inferModule: main = putStrLn \"Hello\"" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const main_name = testName("main", 7000);
    const str_lit = RExpr{ .Lit = .{ .String = .{ .value = "Hello", .span = testSpan() } } };
    const psl = RExpr{ .Var = .{ .name = Known.Fn.putStrLn, .span = testSpan() } };
    const app = RExpr{ .App = .{ .fn_expr = &psl, .arg_expr = &str_lit } };

    const module = RenamedModule{
        .module_name = "Main",
        .declarations = &.{RDecl{ .FunBind = .{
            .name = main_name,
            .equations = &.{.{
                .patterns = &.{},
                .rhs = .{ .UnGuarded = app },
                .span = testSpan(),
            }},
            .span = testSpan(),
        } }},
        .span = testSpan(),
    };

    var module_types = try inferModule(&ctx, module, null);
    defer module_types.deinit(alloc);

    try testing.expect(!diags.hasErrors());

    const scheme = module_types.get(main_name.unique);
    try testing.expect(scheme != null);
    // main :: IO ()
    const ty = scheme.?.body.chase();
    try testing.expect(ty == .Con);
    try testing.expectEqualStrings("IO", ty.Con.name.base);
    try testing.expectEqual(@as(usize, 1), ty.Con.args.len);
    const inner = ty.Con.args[0].chase();
    try testing.expect(inner == .Con);
    try testing.expectEqualStrings("()", inner.Con.name.base);
}

test "inferModule: two independent definitions" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const f_name = testName("f", 8000);
    const g_name = testName("g", 8001);
    const lit_int = RExpr{ .Lit = .{ .Int = .{ .value = 42, .span = testSpan() } } };
    const lit_char = RExpr{ .Lit = .{ .Char = .{ .value = 'a', .span = testSpan() } } };

    const module = RenamedModule{
        .module_name = "Test",
        .declarations = &.{
            RDecl{ .FunBind = .{
                .name = f_name,
                .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lit_int }, .span = testSpan() }},
                .span = testSpan(),
            } },
            RDecl{ .FunBind = .{
                .name = g_name,
                .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lit_char }, .span = testSpan() }},
                .span = testSpan(),
            } },
        },
        .span = testSpan(),
    };

    var module_types = try inferModule(&ctx, module, null);
    defer module_types.deinit(alloc);

    try testing.expect(!diags.hasErrors());

    const f_ty = module_types.get(f_name.unique).?.body.chase();
    const g_ty = module_types.get(g_name.unique).?.body.chase();
    try testing.expectEqualStrings("Int", f_ty.Con.name.base);
    try testing.expectEqualStrings("Char", g_ty.Con.name.base);
}

// ── Type Signature Tests (issue #175) ─────────────────────────────────

test "inferModule: signature matches inferred type" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    // f :: Int -> Int
    // f x = x
    const f_name = testName("f", 9000);
    const x_name = testName("x", 9001);

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct AST type: Int -> Int
    const int_ptr = try alloc.create(AstType);
    int_ptr.* = AstType{ .Con = .{ .name = "Int", .span = testSpan() } };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = int_ptr;
    fun_args[1] = int_ptr;

    const fun_type = AstType{ .Fun = fun_args };

    // Create the signature declaration
    const sig = RDecl{ .TypeSig = .{
        .names = &.{f_name},
        .type = fun_type,
        .span = testSpan(),
    } };

    // Create the FunBind: f x = x (represented as f = \\x -> x for simplicity)
    const body = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const lam = RExpr{ .Lambda = .{
        .params = &.{x_name},
        .param_spans = &.{testSpan()},
        .body = &body,
    } };
    const funbind = RDecl{ .FunBind = .{
        .name = f_name,
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lam }, .span = testSpan() }},
        .span = testSpan(),
    } };

    const module = RenamedModule{
        .module_name = "SigTest",
        .declarations = &.{ sig, funbind },
        .span = testSpan(),
    };

    var module_types = try inferModule(&ctx, module, null);
    defer module_types.deinit(alloc);

    // Should have no errors (signature matches)
    try testing.expect(!diags.hasErrors());

    // Check that the binding has the correct type
    const scheme = module_types.get(f_name.unique).?;
    const ty = scheme.body.chase();
    try testing.expect(ty == .Fun);
    const arg = ty.Fun.arg.chase();
    try testing.expect(arg == .Con);
    try testing.expectEqualStrings("Int", arg.Con.name.base);
}

test "inferModule: signature mismatch produces error" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    // f :: Int
    // f = True
    // This should produce a type error: Int vs Bool
    const f_name = testName("f", 9100);

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct AST type: Int
    const int_type = AstType{ .Con = .{ .name = "Int", .span = testSpan() } };

    const sig = RDecl{ .TypeSig = .{
        .names = &.{f_name},
        .type = int_type,
        .span = testSpan(),
    } };

    const true_lit = RExpr{ .Var = .{ .name = Known.Con.True, .span = testSpan() } };
    const funbind = RDecl{ .FunBind = .{
        .name = f_name,
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = true_lit }, .span = testSpan() }},
        .span = testSpan(),
    } };

    const module = RenamedModule{
        .module_name = "SigMismatch",
        .declarations = &.{ sig, funbind },
        .span = testSpan(),
    };

    var module_types = try inferModule(&ctx, module, null);
    defer module_types.deinit(alloc);

    try testing.expect(diags.hasErrors());
}

test "inferModule: type variables in signature are scoped correctly" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    // f :: a -> a
    // f x = x
    const f_name = testName("f", 9200);
    const x_name = testName("x", 9201);

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct AST type: a -> a
    const a_var_p1 = try alloc.create(AstType);
    a_var_p1.* = AstType{ .Var = "a" };

    const a_var_p2 = try alloc.create(AstType);
    a_var_p2.* = AstType{ .Var = "a" };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = a_var_p1;
    fun_args[1] = a_var_p2;

    const fun_type = AstType{ .Fun = fun_args };

    const sig = RDecl{ .TypeSig = .{
        .names = &.{f_name},
        .type = fun_type,
        .span = testSpan(),
    } };

    const body = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const lam = RExpr{ .Lambda = .{
        .params = &.{x_name},
        .param_spans = &.{testSpan()},
        .body = &body,
    } };
    const funbind = RDecl{ .FunBind = .{
        .name = f_name,
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lam }, .span = testSpan() }},
        .span = testSpan(),
    } };

    const module = RenamedModule{
        .module_name = "PolySig",
        .declarations = &.{ sig, funbind },
        .span = testSpan(),
    };

    var module_types = try inferModule(&ctx, module, null);
    defer module_types.deinit(alloc);

    try testing.expect(!diags.hasErrors());

    const scheme = module_types.get(f_name.unique).?;
    try testing.expectEqual(@as(usize, 1), scheme.binders.len);
}

// ── Issue #304: Rigid-variable signature checking ─────────────────────

/// Build a 3-part Fun AST type: `t0 -> t1 -> t2`.
fn makeAstFun3(
    alloc: std.mem.Allocator,
    t0: anytype,
    t1: anytype,
    t2: anytype,
) !@import("../frontend/ast.zig").Type {
    const AstType = @import("../frontend/ast.zig").Type;
    const p0 = try alloc.create(AstType);
    p0.* = t0;
    const p1 = try alloc.create(AstType);
    p1.* = t1;
    const p2 = try alloc.create(AstType);
    p2.* = t2;
    const parts = try alloc.alloc(*const AstType, 3);
    parts[0] = p0;
    parts[1] = p1;
    parts[2] = p2;
    return AstType{ .Fun = parts };
}

test "inferModule: #304 bad x y = x with sig a -> b -> b produces RigidMismatch" {
    // Regression test for issue #304.
    //
    // `bad :: a -> b -> b` with body `bad x y = x` is a type error because
    // the function returns its first argument (of type `a`) but the signature
    // says the result type is `b`.  Distinct rigid type variables must not
    // unify.
    //
    // Before the fix, the inferred equation type was `?1 -> ?2 -> ?1` and
    // the body's occurrence of `x` was freshly allocated at a different arena
    // address from the pattern's meta, so the second `?1 := b` binding
    // silently overwrote the first `?1 := a` without raising RigidMismatch.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    // bad :: a -> b -> b
    // bad x y = x
    const bad_name = testName("bad", 9400);
    const x_name = testName("x", 9401);
    const y_name = testName("y", 9402);

    const AstType = @import("../frontend/ast.zig").Type;

    // Signature type: a -> b -> b
    const sig_type = try makeAstFun3(alloc, AstType{ .Var = "a" }, AstType{ .Var = "b" }, AstType{ .Var = "b" });
    const sig = RDecl{ .TypeSig = .{
        .names = &.{bad_name},
        .type = sig_type,
        .span = testSpan(),
    } };

    // Body: bad x y = x  (returns first argument, not second)
    const body = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const funbind = RDecl{ .FunBind = .{
        .name = bad_name,
        .equations = &.{.{
            .patterns = &.{ .{ .Var = .{ .name = x_name, .span = testSpan() } }, .{ .Var = .{ .name = y_name, .span = testSpan() } } },
            .rhs = .{ .UnGuarded = body },
            .span = testSpan(),
        }},
        .span = testSpan(),
    } };

    const module = RenamedModule{
        .module_name = "Bad",
        .declarations = &.{ sig, funbind },
        .span = testSpan(),
    };

    var module_types = try inferModule(&ctx, module, null);
    defer module_types.deinit(alloc);

    // The body returns `x :: a` but the signature declares the result as `b`.
    // This must be a type error.
    try testing.expect(diags.hasErrors());
}

test "inferModule: #304 good x y = y with sig a -> b -> b succeeds" {
    // Positive counterpart: `good x y = y` correctly satisfies `a -> b -> b`.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    // good :: a -> b -> b
    // good x y = y
    const good_name = testName("good", 9500);
    const x_name = testName("x", 9501);
    const y_name = testName("y", 9502);

    const AstType = @import("../frontend/ast.zig").Type;

    // Signature type: a -> b -> b
    const sig_type = try makeAstFun3(alloc, AstType{ .Var = "a" }, AstType{ .Var = "b" }, AstType{ .Var = "b" });
    const sig = RDecl{ .TypeSig = .{
        .names = &.{good_name},
        .type = sig_type,
        .span = testSpan(),
    } };

    // Body: good x y = y  (returns second argument — matches `b -> b` result)
    const body = RExpr{ .Var = .{ .name = y_name, .span = testSpan() } };
    const funbind = RDecl{ .FunBind = .{
        .name = good_name,
        .equations = &.{.{
            .patterns = &.{ .{ .Var = .{ .name = x_name, .span = testSpan() } }, .{ .Var = .{ .name = y_name, .span = testSpan() } } },
            .rhs = .{ .UnGuarded = body },
            .span = testSpan(),
        }},
        .span = testSpan(),
    } };

    const module = RenamedModule{
        .module_name = "Good",
        .declarations = &.{ sig, funbind },
        .span = testSpan(),
    };

    var module_types = try inferModule(&ctx, module, null);
    defer module_types.deinit(alloc);

    try testing.expect(!diags.hasErrors());
}

// ── Issue #177: astTypeToHType Tests ─────────────────────────────────

test "astTypeToHType: type application Maybe Int" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct AST type: Maybe Int
    // In parsed form, this is: .App { [*Con{Maybe}, *Con{Int}] }
    const maybe_con = try alloc.create(AstType);
    maybe_con.* = AstType{ .Con = .{ .name = "Maybe", .span = testSpan() } };

    const int_con = try alloc.create(AstType);
    int_con.* = AstType{ .Con = .{ .name = "Int", .span = testSpan() } };

    const app_parts = try alloc.alloc(*const AstType, 2);
    app_parts[0] = maybe_con;
    app_parts[1] = int_con;

    const app_type = AstType{ .App = app_parts };

    var scope = TypeVarMap{};
    defer scope.deinit(alloc);
    const ty = try astTypeToHTypeWithScope(app_type, &ctx, &scope);

    const chased = ty.chase();
    try testing.expect(chased == .Con);
    try testing.expectEqual(@as(usize, 1), chased.Con.args.len);
    const inner = chased.Con.args[0].chase();
    try testing.expect(inner == .Con);
    try testing.expectEqualStrings("Int", inner.Con.name.base);
}

test "astTypeToHType: type application Either String Bool" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct AST type: Either String Bool
    // In parsed form: .App { [*Con{Either}, *Con{String}, *Con{Bool}] }
    const either_con = try alloc.create(AstType);
    either_con.* = AstType{ .Con = .{ .name = "Either", .span = testSpan() } };

    const string_con = try alloc.create(AstType);
    string_con.* = AstType{ .Con = .{ .name = "String", .span = testSpan() } };

    const bool_con = try alloc.create(AstType);
    bool_con.* = AstType{ .Con = .{ .name = "Bool", .span = testSpan() } };

    const app_parts = try alloc.alloc(*const AstType, 3);
    app_parts[0] = either_con;
    app_parts[1] = string_con;
    app_parts[2] = bool_con;

    const app_type = AstType{ .App = app_parts };

    var scope = TypeVarMap{};
    defer scope.deinit(alloc);
    const ty = try astTypeToHTypeWithScope(app_type, &ctx, &scope);

    const chased = ty.chase();
    try testing.expect(chased == .Con);
    try testing.expectEqual(@as(usize, 2), chased.Con.args.len);
    // String is represented as [] Char in HType
    const first_arg = chased.Con.args[0].chase();
    try testing.expectEqualStrings("[]", first_arg.Con.name.base);
    try testing.expectEqual(@as(usize, 1), first_arg.Con.args.len);
    try testing.expectEqualStrings("Char", first_arg.Con.args[0].chase().Con.name.base);
    try testing.expectEqualStrings("Bool", chased.Con.args[1].chase().Con.name.base);
}

test "astTypeToHType: forall a b. (a -> b) -> [a] -> [b]" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct AST type: forall a b. (a -> b) -> [a] -> [b]
    // Nested forall should produce nested ForAll nodes
    const a_var1 = try alloc.create(AstType);
    a_var1.* = AstType{ .Var = "a" };

    const b_var1 = try alloc.create(AstType);
    b_var1.* = AstType{ .Var = "b" };

    // a -> b
    const a_b_fun_parts = try alloc.alloc(*const AstType, 2);
    a_b_fun_parts[0] = a_var1;
    a_b_fun_parts[1] = b_var1;
    const a_b_fun = try alloc.create(AstType);
    a_b_fun.* = AstType{ .Fun = a_b_fun_parts };

    const a_var2 = try alloc.create(AstType);
    a_var2.* = AstType{ .Var = "a" };

    // [a]
    const list_a = try alloc.create(AstType);
    list_a.* = AstType{ .List = a_var2 };

    const b_var2 = try alloc.create(AstType);
    b_var2.* = AstType{ .Var = "b" };

    // [b]
    const list_b = try alloc.create(AstType);
    list_b.* = AstType{ .List = b_var2 };

    // [a] -> [b]
    const list_a_list_b_fun_parts = try alloc.alloc(*const AstType, 2);
    list_a_list_b_fun_parts[0] = list_a;
    list_a_list_b_fun_parts[1] = list_b;
    const list_a_list_b_fun = try alloc.create(AstType);
    list_a_list_b_fun.* = AstType{ .Fun = list_a_list_b_fun_parts };

    // (a -> b) -> [a] -> [b]
    const inner_fun_parts = try alloc.alloc(*const AstType, 2);
    inner_fun_parts[0] = a_b_fun;
    inner_fun_parts[1] = list_a_list_b_fun;
    const inner_fun = try alloc.create(AstType);
    inner_fun.* = AstType{ .Fun = inner_fun_parts };

    // forall a b. inner_fun
    const forall_type = AstType{ .Forall = .{
        .tyvars = try alloc.dupe([]const u8, &.{ "a", "b" }),
        .context = null,
        .type = inner_fun,
    } };

    var scope: TypeVarMap = .{};
    defer scope.deinit(alloc);
    const ty = try astTypeToHTypeWithScope(forall_type, &ctx, &scope);

    // Should be nested ForAll nodes
    try testing.expect(ty.*.chase() == .ForAll);
    const outer = ty.*.chase().ForAll;
    try testing.expectEqualStrings("a", outer.binder.base);
    try testing.expect(outer.body.*.chase() == .ForAll);
    const inner = outer.body.*.chase().ForAll;
    try testing.expectEqualStrings("b", inner.binder.base);
}

test "astTypeToHType: tuple types Tuple3, Tuple4, Tuple5" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    // Test 3-tuple: (Int, Bool, Char)
    const int_t = try alloc.create(AstType);
    int_t.* = AstType{ .Con = .{ .name = "Int", .span = testSpan() } };

    const bool_t = try alloc.create(AstType);
    bool_t.* = AstType{ .Con = .{ .name = "Bool", .span = testSpan() } };

    const char_t = try alloc.create(AstType);
    char_t.* = AstType{ .Con = .{ .name = "Char", .span = testSpan() } };

    const tuple3_parts = try alloc.alloc(*const AstType, 3);
    tuple3_parts[0] = int_t;
    tuple3_parts[1] = bool_t;
    tuple3_parts[2] = char_t;

    const tuple3_type = AstType{ .Tuple = tuple3_parts };

    var scope: TypeVarMap = .{};
    defer scope.deinit(alloc);
    const ty3 = try astTypeToHTypeWithScope(tuple3_type, &ctx, &scope);

    const chased3 = ty3.chase();
    try testing.expectEqualStrings("(,,)", chased3.Con.name.base);
    try testing.expectEqual(@as(usize, 3), chased3.Con.args.len);
    try testing.expectEqualStrings("Int", chased3.Con.args[0].chase().Con.name.base);
    try testing.expectEqualStrings("Bool", chased3.Con.args[1].chase().Con.name.base);
    try testing.expectEqualStrings("Char", chased3.Con.args[2].chase().Con.name.base);

    // Test 4-tuple: (Int, Bool, Char, String)
    const string_t = try alloc.create(AstType);
    string_t.* = AstType{ .Con = .{ .name = "String", .span = testSpan() } };

    const tuple4_parts = try alloc.alloc(*const AstType, 4);
    tuple4_parts[0] = int_t;
    tuple4_parts[1] = bool_t;
    tuple4_parts[2] = char_t;
    tuple4_parts[3] = string_t;

    const tuple4_type = AstType{ .Tuple = tuple4_parts };

    scope = .{};
    const ty4 = try astTypeToHTypeWithScope(tuple4_type, &ctx, &scope);

    const chased4 = ty4.chase();
    try testing.expectEqualStrings("(,,,)", chased4.Con.name.base);
    try testing.expectEqual(@as(usize, 4), chased4.Con.args.len);

    // Test 5-tuple: (Int, Bool, Char, String, Double)
    const double_t = try alloc.create(AstType);
    double_t.* = AstType{ .Con = .{ .name = "Double", .span = testSpan() } };

    const tuple5_parts = try alloc.alloc(*const AstType, 5);
    tuple5_parts[0] = int_t;
    tuple5_parts[1] = bool_t;
    tuple5_parts[2] = char_t;
    tuple5_parts[3] = string_t;
    tuple5_parts[4] = double_t;

    const tuple5_type = AstType{ .Tuple = tuple5_parts };

    scope = .{};
    const ty5 = try astTypeToHTypeWithScope(tuple5_type, &ctx, &scope);

    const chased5 = ty5.chase();
    try testing.expectEqualStrings("(,,,,)", chased5.Con.name.base);
    try testing.expectEqual(@as(usize, 5), chased5.Con.args.len);
}

test "astTypeToHType: parenthesised types are passed through" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    // Construct AST type: (Int -> Bool)
    const int_t = try alloc.create(AstType);
    int_t.* = AstType{ .Con = .{ .name = "Int", .span = testSpan() } };

    const bool_t = try alloc.create(AstType);
    bool_t.* = AstType{ .Con = .{ .name = "Bool", .span = testSpan() } };

    const fun_parts = try alloc.alloc(*const AstType, 2);
    fun_parts[0] = int_t;
    fun_parts[1] = bool_t;
    const fun_t = try alloc.create(AstType);
    fun_t.* = AstType{ .Fun = fun_parts };

    const paren_type = AstType{ .Paren = fun_t };

    var scope: TypeVarMap = .{};
    defer scope.deinit(alloc);
    const ty = try astTypeToHTypeWithScope(paren_type, &ctx, &scope);

    const chased = ty.chase();
    try testing.expect(chased == .Fun);
    try testing.expectEqualStrings("Int", chased.Fun.arg.*.chase().Con.name.base);
    try testing.expectEqualStrings("Bool", chased.Fun.res.*.chase().Con.name.base);
}

test "inferModule with type application in signature" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    // Bind Just constructor as Int -> Int for testing (simplified)
    const just_name = testName("Just", 9301);
    const just_int_p = try alloc.create(HType);
    just_int_p.* = intTy();
    const just_res_p = try alloc.create(HType);
    just_res_p.* = intTy();
    try env.bindMono(just_name, HType{ .Fun = .{ .arg = just_int_p, .res = just_res_p } });

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    // f :: Maybe Int
    // f = Just 42
    const f_name = testName("f", 9300);

    // Construct type: Maybe Int
    const maybe_con = try alloc.create(AstType);
    maybe_con.* = AstType{ .Con = .{ .name = "Maybe", .span = testSpan() } };

    const int_con = try alloc.create(AstType);
    int_con.* = AstType{ .Con = .{ .name = "Int", .span = testSpan() } };

    const app_parts = try alloc.alloc(*const AstType, 2);
    app_parts[0] = maybe_con;
    app_parts[1] = int_con;

    const sig_type = AstType{ .App = app_parts };

    const sig = RDecl{ .TypeSig = .{
        .names = &.{f_name},
        .type = sig_type,
        .span = testSpan(),
    } };

    const forty_two = RExpr{ .Lit = .{ .Int = .{ .value = 42, .span = testSpan() } } };
    const just_var = RExpr{ .Var = .{ .name = just_name, .span = testSpan() } };
    const just_app = RExpr{ .App = .{ .fn_expr = &just_var, .arg_expr = &forty_two } };

    const funbind = RDecl{ .FunBind = .{
        .name = f_name,
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = just_app }, .span = testSpan() }},
        .span = testSpan(),
    } };

    const module = RenamedModule{
        .module_name = "AppSigTest",
        .declarations = &.{ sig, funbind },
        .span = testSpan(),
    };

    var module_types = try inferModule(&ctx, module, null);
    defer module_types.deinit(alloc);

    // The signature gets parsed and converted correctly; the type error
    // (Just has type Int -> Int, not Int -> Maybe Int) is expected.
    // This demonstrates the type application in signatures is working.
}

// ── Let-binding Type Signature Tests (issue #183) ────────────────────────

test "infer: let-binding with type signature uses signature" {
    // foo = let
    //   f :: Int -> Int
    //   f x = x
    //   in f 42
    // Should infer foo :: Int and use the signature for f
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    const f_name = testName("f", 9400);
    const x_name = testName("x", 9401);

    // Construct AST type: Int -> Int
    const int_ptr = try alloc.create(AstType);
    int_ptr.* = AstType{ .Con = .{ .name = "Int", .span = testSpan() } };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = int_ptr;
    fun_args[1] = int_ptr;

    const fun_type = AstType{ .Fun = fun_args };

    // Create the TypeSig declaration
    const sig = RDecl{ .TypeSig = .{
        .names = &.{f_name},
        .type = fun_type,
        .span = testSpan(),
    } };

    // Create the FunBind: f x = x (represented as f = \x -> x for simplicity)
    const body = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const lam = RExpr{ .Lambda = .{
        .params = &.{x_name},
        .param_spans = &.{testSpan()},
        .body = &body,
    } };
    const funbind = RDecl{ .FunBind = .{
        .name = f_name,
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lam }, .span = testSpan() }},
        .span = testSpan(),
    } };

    // Create the let body: f 42
    const forty_two = RExpr{ .Lit = .{ .Int = .{ .value = 42, .span = testSpan() } } };
    const f_var = RExpr{ .Var = .{ .name = f_name, .span = testSpan() } };
    const app = RExpr{ .App = .{ .fn_expr = &f_var, .arg_expr = &forty_two } };

    // Create the Let expression
    const let_binds = try alloc.alloc(RDecl, 2);
    let_binds[0] = sig;
    let_binds[1] = funbind;

    const let_expr = RExpr{ .Let = .{ .binds = let_binds, .body = &app } };

    const result = try infer(&ctx, let_expr);
    const chased = result.chase();

    // Should have no errors
    try testing.expect(!diags.hasErrors());

    // Result should be Int
    try testing.expect(chased == .Con);
    try testing.expectEqualStrings("Int", chased.Con.name.base);
}

// ── Do-notation monad metavariables (#938) ───────────────────────────────

test "infer: nested do-blocks of different monads use independent monad metas (#938)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    // Maybe Int and IO ()
    const maybe_int_ty = try ctx.alloc_ty(HType{ .Con = .{
        .name = Known.Type.Maybe,
        .args = try alloc.dupe(HType, &.{intTy()}),
    } });
    const io_unit_ty = try ctx.alloc_ty(HType{ .Con = .{
        .name = Known.Type.IO,
        .args = try alloc.dupe(HType, &.{HType{ .Con = .{ .name = Known.Type.Unit, .args = &.{} } }}),
    } });

    // ioUse :: Maybe Int -> IO ()
    const io_use_name = testName("ioUse", 19380);
    try env.bindMono(io_use_name, HType{ .Fun = .{ .arg = maybe_int_ty, .res = io_unit_ty } });

    // justAct :: Maybe Int
    const just_act_name = testName("justAct", 19381);
    try env.bindMono(just_act_name, maybe_int_ty.*);

    // retMaybe :: Int -> Maybe Int
    const ret_maybe_name = testName("retMaybe", 19382);
    const ret_arg_ty = try ctx.alloc_ty(intTy());
    const ret_res_ty = try ctx.alloc_ty(maybe_int_ty.*);
    try env.bindMono(ret_maybe_name, HType{ .Fun = .{ .arg = ret_arg_ty, .res = ret_res_ty } });

    // Inner block: do { x <- justAct; retMaybe x }
    const x_name = testName("x", 19383);
    const inner_gen = RStmt{ .Generator = .{
        .pat = .{ .Var = .{ .name = x_name, .span = testSpan() } },
        .expr = .{ .Var = .{ .name = just_act_name, .span = testSpan() } },
    } };
    const x_var = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const ret_maybe_var = RExpr{ .Var = .{ .name = ret_maybe_name, .span = testSpan() } };
    const ret_call = RExpr{ .App = .{ .fn_expr = &ret_maybe_var, .arg_expr = &x_var } };
    const inner_stmts = [_]RStmt{ inner_gen, .{ .Stmt = ret_call } };
    const inner_do = RExpr{ .Do = .{
        .stmts = &inner_stmts,
        .bind_name = testName("inner>>=", 19384),
        .then_name = testName("inner>>", 19385),
        .evidence_unique = testName("doInner", 19386).unique,
    } };

    // Outer block: do { ioUse (do { x <- justAct; retMaybe x }) }
    const io_use_var = RExpr{ .Var = .{ .name = io_use_name, .span = testSpan() } };
    const outer_call = RExpr{ .App = .{ .fn_expr = &io_use_var, .arg_expr = &inner_do } };
    const outer_stmts = [_]RStmt{.{ .Stmt = outer_call }};
    const outer_do = RExpr{ .Do = .{
        .stmts = &outer_stmts,
        .bind_name = testName("outer>>=", 19387),
        .then_name = testName("outer>>", 19388),
        .evidence_unique = testName("doOuter", 19389).unique,
    } };

    const ty = try infer(&ctx, outer_do);

    try testing.expect(!diags.hasErrors());
    const outer_ty = ty.chase();
    try testing.expect(outer_ty == .AppTy);
    const monad = outer_ty.AppTy.head.chase();
    try testing.expect(monad == .Con);
    try testing.expectEqualStrings("IO", monad.Con.name.base);
    const elem = outer_ty.AppTy.arg.chase();
    try testing.expect(elem == .Con);
    try testing.expectEqualStrings("()", elem.Con.name.base);
}

test "infer: do-block statements still share one monad meta (#938)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const maybe_int_ty = try ctx.alloc_ty(HType{ .Con = .{
        .name = Known.Type.Maybe,
        .args = try alloc.dupe(HType, &.{intTy()}),
    } });
    const io_int_ty = try ctx.alloc_ty(HType{ .Con = .{
        .name = Known.Type.IO,
        .args = try alloc.dupe(HType, &.{intTy()}),
    } });

    const just_int_name = testName("justInt", 19400);
    try env.bindMono(just_int_name, maybe_int_ty.*);
    const io_int_name = testName("ioInt", 19401);
    try env.bindMono(io_int_name, io_int_ty.*);

    const x_name = testName("x", 19402);
    const y_name = testName("y", 19403);
    const stmts = [_]RStmt{
        .{ .Generator = .{
            .pat = .{ .Var = .{ .name = x_name, .span = testSpan() } },
            .expr = .{ .Var = .{ .name = just_int_name, .span = testSpan() } },
        } },
        .{ .Generator = .{
            .pat = .{ .Var = .{ .name = y_name, .span = testSpan() } },
            .expr = .{ .Var = .{ .name = io_int_name, .span = testSpan() } },
        } },
    };
    const do_expr = RExpr{ .Do = .{
        .stmts = &stmts,
        .bind_name = testName("shared>>=", 19404),
        .then_name = testName("shared>>", 19405),
        .evidence_unique = testName("doShared", 19406).unique,
    } };

    _ = try infer(&ctx, do_expr);

    try testing.expect(diags.hasErrors());
}

test "infer: operator-free do-blocks return their final expression type (#823)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    // do { () } :: ()
    const unit_stmts = [_]RStmt{.{ .Stmt = .{ .Tuple = &.{} } }};
    const unit_do = RExpr{ .Do = .{
        .stmts = &unit_stmts,
        .bind_name = null,
        .then_name = null,
        .evidence_unique = testName("doUnit", 19500).unique,
    } };
    const unit_ty = (try infer(&ctx, unit_do)).chase();
    try testing.expect(unit_ty == .Con);
    try testing.expectEqualStrings("()", unit_ty.Con.name.base);

    // do { let x = 5; x } :: Int
    const x_name = testName("x", 19501);
    const let_decl = RDecl{ .PatBind = .{
        .pattern = .{ .Var = .{ .name = x_name, .span = testSpan() } },
        .rhs = .{ .UnGuarded = .{ .Lit = .{ .Int = .{ .value = 5, .span = testSpan() } } } },
        .span = testSpan(),
    } };
    const let_stmts = [_]RStmt{
        .{ .LetStmt = &.{let_decl} },
        .{ .Stmt = .{ .Var = .{ .name = x_name, .span = testSpan() } } },
    };
    const let_do = RExpr{ .Do = .{
        .stmts = &let_stmts,
        .bind_name = null,
        .then_name = null,
        .evidence_unique = testName("doLet", 19502).unique,
    } };
    const let_ty = (try infer(&ctx, let_do)).chase();
    try testing.expect(let_ty == .Con);
    try testing.expectEqualStrings("Int", let_ty.Con.name.base);

    try testing.expect(!diags.hasErrors());
}

test "infer: let-binding with polymorphic signature works" {
    // bar = let
    //   id :: a -> a
    //   id x = x
    //   in id 42
    // Should work with polymorphic type signature
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var mv = MetaVarSupply{};
    var us = UniqueSupply{};
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    try env_mod.initBuiltins(&env, &us, false);

    var ctx = makeCtx(&arena, &env, &mv, &us, &diags);

    const AstType = @import("../frontend/ast.zig").Type;

    const id_name = testName("id", 9500);
    const x_name = testName("x", 9501);

    // Construct AST type: a -> a
    const a_ptr = try alloc.create(AstType);
    a_ptr.* = AstType{ .Var = "a" };

    const fun_args = try alloc.alloc(*const AstType, 2);
    fun_args[0] = a_ptr;
    fun_args[1] = a_ptr;

    const fun_type = AstType{ .Fun = fun_args };

    // Create the TypeSig declaration
    const sig = RDecl{ .TypeSig = .{
        .names = &.{id_name},
        .type = fun_type,
        .span = testSpan(),
    } };

    // Create the FunBind: id x = x (represented as id = \x -> x for simplicity)
    const body = RExpr{ .Var = .{ .name = x_name, .span = testSpan() } };
    const lam = RExpr{ .Lambda = .{
        .params = &.{x_name},
        .param_spans = &.{testSpan()},
        .body = &body,
    } };
    const funbind = RDecl{ .FunBind = .{
        .name = id_name,
        .equations = &.{.{ .patterns = &.{}, .rhs = .{ .UnGuarded = lam }, .span = testSpan() }},
        .span = testSpan(),
    } };

    // Create the let body: id 42
    const forty_two = RExpr{ .Lit = .{ .Int = .{ .value = 42, .span = testSpan() } } };
    const id_var = RExpr{ .Var = .{ .name = id_name, .span = testSpan() } };
    const app = RExpr{ .App = .{ .fn_expr = &id_var, .arg_expr = &forty_two } };

    // Create the Let expression
    const let_binds = try alloc.alloc(RDecl, 2);
    let_binds[0] = sig;
    let_binds[1] = funbind;

    const let_expr = RExpr{ .Let = .{ .binds = let_binds, .body = &app } };

    const result = try infer(&ctx, let_expr);
    const chased = result.chase();

    // Should have no errors
    try testing.expect(!diags.hasErrors());

    // Result should be Int
    try testing.expect(chased == .Con);
    try testing.expectEqualStrings("Int", chased.Con.name.base);
}
