//! TyEnv — scoped type environment for the bidirectional typechecker.
//!
//! The typechecker needs to look up the type of every in-scope name: lambda
//! parameters, let binders, case alternative bindings, and top-level
//! definitions (including Prelude built-ins).
//!
//! ## Design
//!
//! The environment is a **linked list of frames** — the idiomatic structure
//! for a functional-language typechecker:
//!
//! ```
//! global frame  →  module frame  →  let frame  →  lambda frame
//! [putStrLn,…]     [main,…]         [x = …]        [y]
//! ```
//!
//! Lookup walks the chain from innermost to outermost; the first hit wins,
//! so inner bindings shadow outer ones.  Pushing a scope is O(1) (prepend a
//! frame); popping is O(1) (drop the head).  There is no copy of the outer
//! frames on push.
//!
//! Each frame is a small `std.StringHashMap(TyScheme)` keyed on the *base
//! name* string.  We use base names (not unique IDs) as keys because the
//! renamer has not yet run when the built-in env is populated, and because
//! look-up at use-sites is driven by the source name before renaming.  After
//! the renamer runs, look-up should switch to unique IDs; this is a known
//! future migration (see `docs/decisions/005-typechecking-approach.md`).
//!
//! ## Polymorphism & instantiation
//!
//! Polymorphic names (e.g. `(:) : forall a. a -> [a] -> [a]`) are stored as
//! `TyScheme` values.  Every call to `lookup` instantiates the scheme: each
//! `forall`-bound rigid variable is replaced by a fresh unification
//! metavariable.  This ensures that every use site gets independent type
//! variables, which is the standard Hindley-Milner generalisation invariant.
//!
//! ## Memory
//!
//! `TyEnv` owns a private `std.heap.ArenaAllocator` (the *type arena*) that
//! backs every `HType` tree the env itself allocates — notably the built-in
//! schemes created by `initBuiltins`.  `deinit` tears the arena down in one
//! shot, so there is never any per-node ownership tracking or recursive
//! free of `*const HType` pointers (those pointers may be shared, stack-, or
//! caller-arena-allocated, which is precisely what made an earlier recursive
//! `freeHTypeWithTracking` attempt crash with use-after-free; see #496).
//!
//! Code that mints `HType` nodes destined to be stored in this env (e.g. the
//! built-in initialiser) must allocate them on `typeAllocator()`.  The frame
//! nodes and hash maps themselves are allocated on the *backing* allocator
//! passed to `init`.
//!
//! The typechecker may also `bind` schemes whose bodies it allocated on its
//! own pass arena (not the env's type arena).  Those are not owned by the
//! env: the env never frees individual scheme bodies, only the type arena and
//! the frame/map bookkeeping.  This keeps the ownership boundary crisp — the
//! env owns exactly what it allocated through `typeAllocator()`.

const std = @import("std");
const htype_mod = @import("htype.zig");
const class_env_mod = @import("class_env.zig");

pub const HType = htype_mod.HType;
pub const MetaVar = htype_mod.MetaVar;
pub const MetaVarSupply = htype_mod.MetaVarSupply;
pub const Name = htype_mod.Name;
pub const UniqueSupply = htype_mod.UniqueSupply;
pub const ClassConstraint = class_env_mod.ClassConstraint;

const naming = @import("../naming/unique.zig");
pub const Unique = naming.Unique;
const Known = @import("../naming/known.zig");

/// A single entry in an instantiation substitution: binder unique ID → arena
/// node for a fresh MetaVar.  Using a pointer ensures every occurrence of the
/// same binder in the body maps to the *same* mutable cell, so that solving
/// one occurrence automatically solves all others.
const SubstEntry = struct { id: u64, node: *HType };

// ── TyScheme ───────────────────────────────────────────────────────────

/// A (possibly polymorphic) type scheme: `forall v0 v1 … . body`.
///
/// The `binders` slice holds the unique IDs of the `forall`-bound rigid
/// variables in the body.  Monomorphic types have `binders == &.{}`.
///
/// Instantiation replaces each binder with a fresh `Meta` from the supplied
/// `MetaVarSupply`, producing a monomorphic `HType` ready for unification.
pub const TyScheme = struct {
    /// Unique IDs of the universally-quantified rigid variables.
    /// Slice into the typechecker arena — not owned by `TyScheme`.
    binders: []const u64,

    /// Class constraints on the type variables.
    /// For `Eq a => a -> a`, this contains `[ClassConstraint(Eq, Rigid(a))]`.
    /// Slice into the typechecker arena — not owned by `TyScheme`.
    constraints: []const ClassConstraint,

    /// The body of the scheme. Rigid variables matching `binders[i]` will
    /// be substituted with fresh metavars on instantiation.
    body: HType,

    /// Result of instantiation: the instantiated type plus wanted constraints.
    pub const InstantiateResult = struct {
        /// The instantiated HType with fresh metavars replacing binders.
        ty: HType,
        /// Wanted class constraints (with their types instantiated too).
        wanted: []const ClassConstraint,
    };

    /// Instantiate the scheme: replace each binder with a fresh metavar.
    ///
    /// `alloc` is used to allocate the substituted `HType` nodes (Con args,
    /// Fun/ForAll children).  It should be the typechecker's arena.
    /// `supply` provides fresh metavar IDs.
    ///
    /// Returns both the instantiated type and the wanted constraints
    /// (class constraints with fresh metavars that the solver must discharge).
    pub fn instantiate(
        self: TyScheme,
        alloc: std.mem.Allocator,
        supply: *MetaVarSupply,
    ) std.mem.Allocator.Error!InstantiateResult {
        // Build a mapping from binder unique ID → a single arena-allocated
        // Meta node.  Every occurrence of the same binder in the body will
        // receive the *same pointer*, so solving one occurrence propagates to
        // all others through the shared mutable cell.
        // For small schemes (typically ≤ 4 binders) a linear scan is fine.
        const subst = try alloc.alloc(SubstEntry, self.binders.len);
        defer alloc.free(subst);
        for (self.binders, 0..) |id, i| {
            const node = try alloc.create(HType);
            node.* = HType{ .Meta = supply.fresh() };
            subst[i] = .{ .id = id, .node = node };
        }

        const body_ptr = try instantiateType(self.body, subst, alloc, supply);
        // If the body *is* a substituted binder node — e.g. a nullary class
        // method `minBound :: Bounded a => a` whose body is the bare class
        // tyvar — copying it by value below would sever the alias with the
        // instantiated constraints (which keep the shared pointer in
        // `wanted[].ty`).  A later `unifyNow(inst.ty, Bool)` would then solve
        // only the value copy, leaving the constraint's metavar unsolved and
        // producing no dictionary evidence.  Wrap it in a Meta indirection so
        // the by-value `ty` still chases to the shared cell — mirroring the
        // `Con`-argument handling in `instantiateType`.
        var aliases_binder = false;
        for (subst) |s| {
            if (body_ptr == s.node) {
                aliases_binder = true;
                break;
            }
        }
        const ty = if (aliases_binder)
            HType{ .Meta = .{ .id = supply.fresh().id, .ref = body_ptr } }
        else
            body_ptr.*;

        // Instantiate constraints: substitute binders with fresh metas.
        // IMPORTANT: we store the pointer returned by instantiateType, not
        // a value copy.  This ensures that when the constraint type contains
        // a fresh metavar, it shares the same mutable cell as the type tree.
        // The unifier's solution then propagates to the constraint automatically
        // (fixing the bug where dead MetaVar copies prevented evidence resolution).
        var wanted = try alloc.alloc(ClassConstraint, self.constraints.len);
        var found_any_rigid = false;
        for (self.constraints, 0..) |c, i| {
            const inst_ty = try instantiateType(c.ty.*, subst, alloc, supply);
            wanted[i] = .{
                .class_name = c.class_name,
                .ty = inst_ty,
                .span = c.span,
            };
            // Track if any constraints contain rigid binders (for backward compat)
            if (!found_any_rigid) {
                // Check if the constraint type has any rigids from binders
                if (containsAnyRigid(inst_ty.*, self.binders)) {
                    found_any_rigid = true;
                }
            }
        }

        return .{ .ty = ty, .wanted = wanted };
    }

    /// Convenience: build a monomorphic scheme (no binders, no constraints).
    pub fn mono(ty: HType) TyScheme {
        return .{ .binders = &.{}, .constraints = &.{}, .body = ty };
    }
};

/// Check if `ty` contains any rigid with ID in `binder_ids`.
fn containsAnyRigid(ty: HType, binder_ids: []const u64) bool {
    return switch (ty) {
        .Meta => |mv| if (mv.ref) |next| containsAnyRigid(next.*, binder_ids) else false,
        .Rigid => |name| blk: {
            for (binder_ids) |id| if (id == name.unique.value) break :blk true;
            break :blk false;
        },
        .Con => |c| {
            for (c.args) |arg| {
                if (containsAnyRigid(arg, binder_ids)) return true;
            }
            return false;
        },
        .AppTy => |at| containsAnyRigid(at.head.*, binder_ids) or containsAnyRigid(at.arg.*, binder_ids),
        .Fun => |f| containsAnyRigid(f.arg.*, binder_ids) or containsAnyRigid(f.res.*, binder_ids),
        .ForAll => |fa| containsAnyRigid(fa.body.*, binder_ids),
    };
}

/// Recursively substitute rigid variables matching `subst` entries with
/// their corresponding fresh metavar nodes.
///
/// Returns a `*HType` (arena pointer) so that binder occurrences can share
/// the *same* arena node — essential for correct let-polymorphism: when the
/// same type variable `a` appears in both `a -> a`, both positions must
/// point to the same mutable MetaVar cell so that solving one (e.g. `a=Int`)
/// automatically resolves the other.
fn instantiateType(
    ty: HType,
    subst: []const SubstEntry,
    alloc: std.mem.Allocator,
    supply: ?*MetaVarSupply,
) std.mem.Allocator.Error!*HType {
    switch (ty) {
        .Meta => |mv| {
            // Follow any solution chain before substituting.
            if (mv.ref) |next| return instantiateType(next.*, subst, alloc, supply);
            // Unsolved metavar — allocate a fresh copy to preserve arena ownership.
            const node = try alloc.create(HType);
            node.* = ty;
            return node;
        },
        .Rigid => |name| {
            // Check if this rigid is one of the binders being substituted.
            // Return the shared binder node directly so all occurrences alias
            // the same mutable cell.
            for (subst) |s| {
                if (name.unique.value == s.id) return s.node;
            }
            // Free rigid — copy onto arena unchanged.
            const node = try alloc.create(HType);
            node.* = ty;
            return node;
        },
        .Con => |c| {
            const new_args = try alloc.alloc(HType, c.args.len);
            for (c.args, 0..) |arg, i| {
                const arg_node = try instantiateType(arg, subst, alloc, supply);
                // Create a Meta indirection that points to the arena node
                // returned by instantiateType.  Without this, Con args are
                // value copies; unification of a copy leaves the original
                // arena meta unsolved (severing the pointer graph).
                if (supply) |s| {
                    new_args[i] = HType{ .Meta = .{ .id = s.fresh().id, .ref = arg_node } };
                } else {
                    new_args[i] = arg_node.*;
                }
            }
            const node = try alloc.create(HType);
            node.* = HType{ .Con = .{ .name = c.name, .args = new_args } };
            return node;
        },
        .AppTy => |at| {
            const new_head = try instantiateType(at.head.*, subst, alloc, supply);
            const new_arg = try instantiateType(at.arg.*, subst, alloc, supply);
            const node = try alloc.create(HType);
            node.* = HType{ .AppTy = .{ .head = new_head, .arg = new_arg } };
            return node;
        },
        .Fun => |f| {
            const new_arg = try instantiateType(f.arg.*, subst, alloc, supply);
            const new_res = try instantiateType(f.res.*, subst, alloc, supply);
            const node = try alloc.create(HType);
            node.* = HType{ .Fun = .{ .arg = new_arg, .res = new_res } };
            return node;
        },
        .ForAll => |fa| {
            // If the ForAll re-binds one of our substitution variables, that
            // binder shadows the outer one — skip substituting it inside.
            // This is the standard capture-avoidance for instantiation.
            //
            // We build a pruned subst on the arena (no defer free — arena
            // owns it for the duration of the typechecking pass).
            var inner_subst: []const SubstEntry = subst;
            for (subst, 0..) |s, i| {
                if (fa.binder.unique.value == s.id) {
                    const pruned = try alloc.alloc(SubstEntry, subst.len - 1);
                    var k: usize = 0;
                    for (subst, 0..) |s2, j| {
                        if (j != i) {
                            pruned[k] = s2;
                            k += 1;
                        }
                    }
                    inner_subst = pruned;
                    break;
                }
            }
            const new_body = try instantiateType(fa.body.*, inner_subst, alloc, supply);
            const node = try alloc.create(HType);
            node.* = HType{ .ForAll = .{ .binder = fa.binder, .body = new_body } };
            return node;
        },
    }
}

// ── Frame ──────────────────────────────────────────────────────────────

/// A single scope frame: a map from unique ID → type scheme, plus a
/// pointer to the enclosing frame.
const Frame = struct {
    /// Bindings in this scope.  Keyed by unique ID.
    bindings: std.AutoHashMapUnmanaged(Unique, TyScheme),
    /// The enclosing frame, or null for the outermost (global) frame.
    outer: ?*Frame,
};

// ── TyEnv ──────────────────────────────────────────────────────────────

/// Scoped type environment for the typechecker.
///
/// Call `push` / `pop` around each syntactic scope.  Prefer `enterScope` /
/// `Scope.exit` for RAII-style management.
pub const TyEnv = struct {
    /// Backing allocator for frame nodes and hash maps.
    alloc: std.mem.Allocator,
    /// Private arena that owns every `HType` tree allocated *by this env*
    /// (e.g. the built-in schemes from `initBuiltins`).  Tearing it down in
    /// `deinit` frees those trees in one shot, with no per-node ownership
    /// tracking — see the module-level "Memory" note.  Heap-boxed so the
    /// `TyEnv` value stays trivially movable (`init` returns by value).
    type_arena: *std.heap.ArenaAllocator,
    /// The current (innermost) frame.  Never null after `init`.
    current: *Frame,

    // ── Lifecycle ──────────────────────────────────────────────────────

    /// Create an empty environment with one (global) frame.
    ///
    /// `alloc` backs the frame/map bookkeeping and the private type arena.
    pub fn init(alloc: std.mem.Allocator) std.mem.Allocator.Error!TyEnv {
        const type_arena = try alloc.create(std.heap.ArenaAllocator);
        errdefer alloc.destroy(type_arena);
        type_arena.* = std.heap.ArenaAllocator.init(alloc);
        errdefer type_arena.deinit();

        const frame = try alloc.create(Frame);
        frame.* = .{ .bindings = .{}, .outer = null };
        return .{ .alloc = alloc, .type_arena = type_arena, .current = frame };
    }

    /// The allocator for `HType` nodes owned by this env.
    ///
    /// Any `HType` tree that will be stored in this env's bindings via the
    /// env's own initialisers (`initBuiltins`) must be allocated here so that
    /// `deinit` reclaims it.  Lookups/instantiations that produce *transient*
    /// types not stored in the env should keep using the caller's allocator.
    ///
    /// Intentionally non-`pub`: keeping the only writer (`initBuiltins`) inside
    /// this module is what makes `deinit`'s arena teardown sound.  Allocations
    /// from this allocator are owned by the `TyEnv` and freed at `deinit`, so
    /// they must never escape into longer-lived state.
    fn typeAllocator(self: *const TyEnv) std.mem.Allocator {
        return self.type_arena.allocator();
    }

    /// Free all frames, their binding maps, and the private type arena.
    pub fn deinit(self: *TyEnv) void {
        var frame: ?*Frame = self.current;
        while (frame) |f| {
            const outer = f.outer;
            f.bindings.deinit(self.alloc);
            self.alloc.destroy(f);
            frame = outer;
        }
        self.type_arena.deinit();
        self.alloc.destroy(self.type_arena);
    }

    // ── Binding ────────────────────────────────────────────────────────

    /// Bind `name` to `scheme` in the current (innermost) frame.
    pub fn bind(self: *TyEnv, name: Name, scheme: TyScheme) std.mem.Allocator.Error!void {
        try self.current.bindings.put(self.alloc, name.unique, scheme);
    }

    /// Convenience: bind `name` to a monomorphic type in the current frame.
    pub fn bindMono(self: *TyEnv, name: Name, ty: HType) std.mem.Allocator.Error!void {
        try self.bind(name, TyScheme.mono(ty));
    }

    // ── Lookup ─────────────────────────────────────────────────────────

    /// Look up `name`, returning its `TyScheme` or `null` if not in scope.
    ///
    /// Walks from the innermost frame outward; the first hit wins.
    pub fn lookupScheme(self: *const TyEnv, unique: Unique) ?TyScheme {
        var frame: ?*Frame = self.current;
        while (frame) |f| {
            if (f.bindings.get(unique)) |scheme| return scheme;
            frame = f.outer;
        }
        return null;
    }

    /// Look up `name` and instantiate its scheme with fresh metavars.
    ///
    /// Returns `null` if the name is not in scope.
    /// Returns an instantiated monomorphic `HType` on success.
    /// Note: Class constraints from the scheme are currently discarded.
    /// For full class support, use `lookupWithConstraints`.
    pub fn lookup(
        self: *const TyEnv,
        unique: Unique,
        alloc: std.mem.Allocator,
        supply: *MetaVarSupply,
    ) std.mem.Allocator.Error!?HType {
        const scheme = self.lookupScheme(unique) orelse return null;
        const result = try scheme.instantiate(alloc, supply);
        // For backward compatibility, ignore constraints
        _ = result.wanted;
        return result.ty;
    }

    /// Look up `name` and instantiate its scheme, returning both type and constraints.
    ///
    /// Returns `null` if the name is not in scope.
    pub fn lookupWithConstraints(
        self: *const TyEnv,
        unique: Unique,
        alloc: std.mem.Allocator,
        supply: *MetaVarSupply,
    ) std.mem.Allocator.Error!?TyScheme.InstantiateResult {
        const scheme = self.lookupScheme(unique) orelse return null;
        return try scheme.instantiate(alloc, supply);
    }

    // ── Scoping ────────────────────────────────────────────────────────

    /// Push a new empty scope frame.
    pub fn push(self: *TyEnv) std.mem.Allocator.Error!void {
        const frame = try self.alloc.create(Frame);
        frame.* = .{ .bindings = .{}, .outer = self.current };
        self.current = frame;
    }

    /// Pop the current scope frame, discarding its bindings.
    ///
    /// Asserts that there is an outer frame (i.e. we are not at the global
    /// scope — you should not pop the global frame).
    pub fn pop(self: *TyEnv) void {
        const frame = self.current;
        std.debug.assert(frame.outer != null); // never pop the global frame
        self.current = frame.outer.?;
        frame.bindings.deinit(self.alloc);
        self.alloc.destroy(frame);
    }

    /// Enter a new scope, returning a `Scope` handle.  Call `Scope.exit`
    /// when done to pop the frame.
    pub fn enterScope(self: *TyEnv) std.mem.Allocator.Error!Scope {
        try self.push();
        return .{ .env = self };
    }

    // ── Free-metavar collection ────────────────────────────────────────

    /// Collect the IDs of all free (unsolved) metavariables appearing in
    /// every `TyScheme` currently in scope, across all frames.
    ///
    /// "Free" here means: the meta appears in a scheme body and is *not*
    /// bound by that scheme's own `binders` list.  These are the metas that
    /// must **not** be generalised at a nested `let`-binding site, because
    /// they are still "active" in the ambient context.
    ///
    /// The caller is responsible for deiniting `out`.
    pub fn collectFreeMetas(
        self: *const TyEnv,
        out: *std.AutoHashMapUnmanaged(u32, void),
        alloc: std.mem.Allocator,
    ) std.mem.Allocator.Error!void {
        var frame: ?*Frame = self.current;
        while (frame) |f| {
            var it = f.bindings.valueIterator();
            while (it.next()) |scheme| {
                try collectSchemeFreeMetas(scheme, out, alloc);
            }
            frame = f.outer;
        }
    }

    /// Collect all schemes from all frames into a map.
    ///
    /// This is used by the REPL to ensure that bindings from previous inputs
    /// are available to the desugarer when compiling subsequent inputs.
    ///
    /// The caller is responsible for deiniting `out`.
    pub fn collectAllSchemes(
        self: *const TyEnv,
        out: *std.AutoHashMapUnmanaged(Unique, TyScheme),
        alloc: std.mem.Allocator,
    ) std.mem.Allocator.Error!void {
        var frame: ?*Frame = self.current;
        while (frame) |f| {
            var it = f.bindings.iterator();
            while (it.next()) |entry| {
                // Skip if already in out (inner shadowing outer)
                if (!out.contains(entry.key_ptr.*)) {
                    try out.put(alloc, entry.key_ptr.*, entry.value_ptr.*);
                }
            }
            frame = f.outer;
        }
    }
};

/// RAII scope handle.  Returned by `TyEnv.enterScope`; call `exit` to pop.
pub const Scope = struct {
    env: *TyEnv,

    pub fn exit(self: Scope) void {
        self.env.pop();
    }
};

// ── Free-metavar helpers ───────────────────────────────────────────────

/// Collect free (unsolved) meta IDs from a single `TyScheme`.
///
/// A meta is "free" in the scheme if it appears in the body and its ID is
/// not listed in `scheme.binders` (those are bound rigids, not free metas).
/// In practice, after generalisation the body contains only rigids, but
/// during inference a monomorphic scheme's body may hold unsolved metas.
fn collectSchemeFreeMetas(
    scheme: *const TyScheme,
    out: *std.AutoHashMapUnmanaged(u32, void),
    alloc: std.mem.Allocator,
) std.mem.Allocator.Error!void {
    // Collect all metas from the body, then remove any that are bound by the
    // scheme's own binders.  Since binders are rigid IDs (u64) and meta IDs
    // are u32, there is no overlap — binders never appear as free metas.
    // We can therefore collect directly without filtering.
    try collectHTypeFreeMetas(scheme.body, out, alloc);
}

/// Recursively collect unsolved meta IDs from an `HType`, chasing solutions.
fn collectHTypeFreeMetas(
    ty: HType,
    out: *std.AutoHashMapUnmanaged(u32, void),
    alloc: std.mem.Allocator,
) std.mem.Allocator.Error!void {
    const current = ty.chase();
    switch (current) {
        .Meta => |mv| try out.put(alloc, mv.id, {}),
        .Rigid => {},
        .Con => |c| for (c.args) |arg| try collectHTypeFreeMetas(arg, out, alloc),
        .AppTy => |at| {
            try collectHTypeFreeMetas(at.head.*, out, alloc);
            try collectHTypeFreeMetas(at.arg.*, out, alloc);
        },
        .Fun => |f| {
            try collectHTypeFreeMetas(f.arg.*, out, alloc);
            try collectHTypeFreeMetas(f.res.*, out, alloc);
        },
        .ForAll => |fa| try collectHTypeFreeMetas(fa.body.*, out, alloc),
    }
}

// ── Built-in environment ───────────────────────────────────────────────

fn filterAllowsValue(filter: ?Known.PreludeFilter, name: []const u8) bool {
    return if (filter) |f| f.allowsValue(name) else true;
}

fn filterAllowsType(filter: ?Known.PreludeFilter, name: []const u8) bool {
    return if (filter) |f| f.allowsType(name) else true;
}

fn filterAllowsConstructor(filter: ?Known.PreludeFilter, type_name: []const u8, con_name: []const u8) bool {
    return if (filter) |f| f.allowsConstructor(type_name, con_name) else true;
}

/// Populate a `TyEnv` with the built-ins needed for M1.
///
/// When `no_implicit_prelude` is true (module carries
/// {-# LANGUAGE NoImplicitPrelude #-}), only wired-in types and constructors
/// are added; Prelude function type signatures are suppressed.
///
/// `supply` is the typechecker's `UniqueSupply` — used to mint fresh
/// `Name` values for the rigid type variables in polymorphic schemes.
///
/// All `HType` trees built here are allocated on the env's private type
/// arena (`env.typeAllocator()`), so `env.deinit()` reclaims them with no
/// per-node tracking.  This is what lets `TyEnv.init → initBuiltins →
/// deinit` run leak-free under `std.testing.allocator` (#496).
pub fn initBuiltins(env: *TyEnv, supply: *UniqueSupply, no_implicit_prelude: bool) std.mem.Allocator.Error!void {
    return initBuiltinsWithPreludeFilter(env, supply, no_implicit_prelude, null);
}

/// Like `initBuiltins`, but restricts wired-in Prelude bindings to those
/// visible under `prelude_filter` (derived from the module's implicit or
/// explicit `import Prelude` specification).  A bare `NoImplicitPrelude`
/// module passes `null` and keeps the legacy wired-in semantics; a
/// `NoImplicitPrelude` module with an explicit `import Prelude` passes a
/// filter and has its import specification honoured.
pub fn initBuiltinsWithPreludeFilter(
    env: *TyEnv,
    supply: *UniqueSupply,
    no_implicit_prelude: bool,
    prelude_filter: ?Known.PreludeFilter,
) std.mem.Allocator.Error!void {
    _ = supply; // reserved for future use if we need to mint fresh IDs for other built-ins
    const filter = prelude_filter;

    // Every HType allocated below is owned by the env's type arena.
    const alloc = env.typeAllocator();

    // ── Type constructor helpers ───────────────────────────────────────
    // These are HType values for common base types.

    const char_ty = conTy(Known.Type.Char);
    const int_ty = conTy(Known.Type.Int);
    const bool_ty = conTy(Known.Type.Bool);
    const double_ty = conTy(Known.Type.Double);
    const unit_ty = conTy(Known.Type.Unit);

    // String = [Char].  Represented as `List Char`.
    const string_ty = try applyTy(Known.Type.List, &.{char_ty}, alloc);

    // ── Wired-in monomorphic bindings ──────────────────────────────────

    // Primitive types
    if (filterAllowsType(filter, "Char")) try env.bindMono(Known.Type.Char, char_ty);
    if (filterAllowsType(filter, "Int")) try env.bindMono(Known.Type.Int, int_ty);
    if (filterAllowsType(filter, "Bool")) try env.bindMono(Known.Type.Bool, bool_ty);
    if (filterAllowsType(filter, "Double")) try env.bindMono(Known.Type.Double, double_ty);

    // Data constructors: True, False
    if (filterAllowsConstructor(filter, "Bool", "True")) try env.bindMono(Known.Con.True, bool_ty);
    if (filterAllowsConstructor(filter, "Bool", "False")) try env.bindMono(Known.Con.False, bool_ty);

    // Unit constructor
    try env.bindMono(Known.Con.Unit, unit_ty);

    // ── Wired-in polymorphic bindings (always present) ─────────────────
    // Each polymorphic binding is a TyScheme{ .binders = &[ids], .body }.

    // (:) : forall a. a -> [a] -> [a]
    {
        const a_id: u64 = 10000; // Rigid variables still need unique IDs; using a high range
        const a_name = Name{ .base = "a", .unique = .{ .value = a_id } };
        const a_ty = rigidTy(a_name);
        const list_a = try applyTy(Known.Type.List, &.{a_ty}, alloc);
        const cons_ty = try funTy(a_ty, try funTy(list_a, list_a, alloc), alloc);
        try env.bind(Known.Con.Cons, .{ .binders = try dupeIds(alloc, &.{a_id}), .constraints = &.{}, .body = cons_ty });
    }

    // [] : forall a. [a]
    {
        const a_id: u64 = 10001;
        const a_name = Name{ .base = "a", .unique = .{ .value = a_id } };
        const a_ty = rigidTy(a_name);
        const list_a = try applyTy(Known.Type.List, &.{a_ty}, alloc);
        try env.bind(Known.Con.Nil, .{ .binders = try dupeIds(alloc, &.{a_id}), .constraints = &.{}, .body = list_a });
    }

    // Tuple constructors (,), (,,), … up to the max wired arity.
    //   (,)  : forall a b.   a -> b -> (a, b)
    //   (,,) : forall a b c. a -> b -> c -> (a, b, c)
    //   …and so on through `Known.Con.max_tuple_arity`.
    {
        // Tyvar display names: a..z for the first 26 elements (so existing
        // 2..7 tuple schemes still read `a b c …`), then `t26`, `t27`, …
        // for the wider arities. Names are cosmetic; uniqueness comes from
        // the per-element id minted below.
        const tv_bases: [Known.Con.max_tuple_arity][]const u8 = comptime blk: {
            @setEvalBranchQuota(50_000);
            var arr: [Known.Con.max_tuple_arity][]const u8 = undefined;
            for (&arr, 0..) |*s, i| {
                s.* = if (i < 26)
                    &[_]u8{@as(u8, 'a') + @as(u8, @intCast(i))}
                else
                    std.fmt.comptimePrint("t{d}", .{i});
            }
            break :blk arr;
        };
        var arity: usize = 2;
        while (arity <= Known.Con.max_tuple_arity) : (arity += 1) {
            const con_name = Known.Con.tuple(arity).?;

            var binder_ids: [Known.Con.max_tuple_arity]u64 = undefined;
            var elem_tys: [Known.Con.max_tuple_arity]HType = undefined;
            for (0..arity) |i| {
                // IDs are minted in a reserved per-arity band to avoid
                // colliding with the other wired-in schemes (10000..10005).
                const id: u64 = 10100 + arity * 10 + i;
                binder_ids[i] = id;
                elem_tys[i] = rigidTy(Name{ .base = tv_bases[i], .unique = .{ .value = id } });
            }

            const result_ty = try applyTy(con_name, elem_tys[0..arity], alloc);
            // Build the curried function type right-to-left:
            // a1 -> (a2 -> … -> (an -> (a1, …, an))).
            var fn_ty = result_ty;
            var j: usize = arity;
            while (j > 0) : (j -= 1) {
                fn_ty = try funTy(elem_tys[j - 1], fn_ty, alloc);
            }

            try env.bind(con_name, .{
                .binders = try dupeIds(alloc, binder_ids[0..arity]),
                .constraints = &.{},
                .body = fn_ty,
            });
        }
    }

    if (no_implicit_prelude and filter == null) return;

    // ── Prelude-only bindings (suppressed by NoImplicitPrelude) ────────

    // IO () — the type of main and putStrLn's return.
    const io_unit = try applyTy(Known.Type.IO, &.{unit_ty}, alloc);

    // putStrLn : String -> IO ()
    if (filterAllowsValue(filter, "putStrLn")) {
        const putStrLn_ty = try funTy(string_ty, io_unit, alloc);
        try env.bindMono(Known.Fn.putStrLn, putStrLn_ty);
    }

    // putStr : String -> IO ()
    if (filterAllowsValue(filter, "putStr")) {
        const putStr_ty = try funTy(string_ty, io_unit, alloc);
        try env.bindMono(Known.Fn.putStr, putStr_ty);
    }

    // otherwise : Bool  (always-true guard sentinel, identical to True)
    if (filterAllowsValue(filter, "otherwise")) try env.bindMono(Known.Fn.otherwise, bool_ty);

    // error : forall a. String -> a
    if (filterAllowsValue(filter, "error")) {
        const a_id: u64 = 10004;
        const a_name = Name{ .base = "a", .unique = .{ .value = a_id } };
        const a_ty = rigidTy(a_name);
        const error_ty = try funTy(string_ty, a_ty, alloc);
        try env.bind(Known.Fn.@"error", .{ .binders = try dupeIds(alloc, &.{a_id}), .constraints = &.{}, .body = error_ty });
    }

    // seq : forall a b. a -> b -> b (#954)
    {
        const a_id: u64 = 10006;
        const b_id: u64 = 10007;
        const a_name = Name{ .base = "a", .unique = .{ .value = a_id } };
        const b_name = Name{ .base = "b", .unique = .{ .value = b_id } };
        const a_ty = rigidTy(a_name);
        const b_ty = rigidTy(b_name);
        const seq_ty = try funTy(a_ty, try funTy(b_ty, b_ty, alloc), alloc);
        try env.bind(Known.Fn.seq, .{ .binders = try dupeIds(alloc, &.{ a_id, b_id }), .constraints = &.{}, .body = seq_ty });
    }

    // undefined : forall a. a
    if (filterAllowsValue(filter, "undefined")) {
        const a_id: u64 = 10005;
        const a_name = Name{ .base = "a", .unique = .{ .value = a_id } };
        const a_ty = rigidTy(a_name);
        try env.bind(Known.Fn.undefined, .{ .binders = try dupeIds(alloc, &.{a_id}), .constraints = &.{}, .body = a_ty });
    }
}

// ── Internal helpers ───────────────────────────────────────────────────

/// Build a nullary `HType.Con` for a primitive type name.
fn conTy(name: Name) HType {
    return HType{ .Con = .{ .name = name, .args = &.{} } };
}

/// Build a rigid type variable `HType.Rigid` with the given name.
fn rigidTy(name: Name) HType {
    return HType{ .Rigid = name };
}

/// Build `HType.Fun{ arg, res }`, allocating `arg` and `res` on `alloc`.
fn funTy(arg: HType, res: HType, alloc: std.mem.Allocator) std.mem.Allocator.Error!HType {
    const p_arg = try alloc.create(HType);
    p_arg.* = arg;
    const p_res = try alloc.create(HType);
    p_res.* = res;
    return HType{ .Fun = .{ .arg = p_arg, .res = p_res } };
}

/// Build a `HType.Con` application: `Maybe Int`, `[Char]`, etc.
fn applyTy(name: Name, args: []const HType, alloc: std.mem.Allocator) std.mem.Allocator.Error!HType {
    const p_args = try alloc.dupe(HType, args);
    return HType{ .Con = .{ .name = name, .args = p_args } };
}

/// Duplicate a slice of `u64` binder IDs onto `alloc`.
fn dupeIds(alloc: std.mem.Allocator, ids: []const u64) std.mem.Allocator.Error![]const u64 {
    return alloc.dupe(u64, ids);
}

// ── Tests ──────────────────────────────────────────────────────────────

const testing = std.testing;

fn testName(base: []const u8, id: u64) Name {
    return .{ .base = base, .unique = .{ .value = id } };
}

fn con0(base: []const u8, id: u64) HType {
    return HType{ .Con = .{ .name = testName(base, id), .args = &.{} } };
}

// ── TyEnv basic operations ─────────────────────────────────────────────

test "TyEnv: lookup unknown name returns null" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var env = try TyEnv.init(arena.allocator());
    defer env.deinit();

    var supply = MetaVarSupply{};
    const result = try env.lookup(Unique{ .value = 999 }, arena.allocator(), &supply);
    try testing.expect(result == null);
}

test "TyEnv: bind and lookup monomorphic type" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var env = try TyEnv.init(alloc);
    defer env.deinit();

    const name = testName("x", 42);
    const int_ty = con0("Int", 0);
    try env.bindMono(name, int_ty);

    var supply = MetaVarSupply{};
    const result = try env.lookup(name.unique, alloc, &supply);
    try testing.expect(result != null);
    try testing.expect(result.? == .Con);
    try testing.expectEqualStrings("Int", result.?.Con.name.base);
}

test "TyEnv: inner binding shadows outer" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var env = try TyEnv.init(alloc);
    defer env.deinit();

    const name = testName("x", 1);

    // Bind x = Int in outer scope.
    try env.bindMono(name, con0("Int", 0));

    // Push inner scope, bind x = Bool.
    try env.push();
    try env.bindMono(name, con0("Bool", 1));

    var supply = MetaVarSupply{};
    const inner = try env.lookup(name.unique, alloc, &supply);
    try testing.expect(inner != null);
    try testing.expectEqualStrings("Bool", inner.?.Con.name.base);

    // Pop inner scope — x should resolve to Int again.
    env.pop();
    const outer = try env.lookup(name.unique, alloc, &supply);
    try testing.expect(outer != null);
    try testing.expectEqualStrings("Int", outer.?.Con.name.base);
}

test "TyEnv: outer bindings visible in inner scope" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var env = try TyEnv.init(alloc);
    defer env.deinit();

    const name = testName("putStrLn", 1);
    try env.bindMono(name, con0("Fn", 0));
    try env.push();

    var supply = MetaVarSupply{};
    const result = try env.lookup(name.unique, alloc, &supply);
    try testing.expect(result != null);
    try testing.expectEqualStrings("Fn", result.?.Con.name.base);

    env.pop();
}

test "TyEnv: enterScope / Scope.exit RAII works" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var env = try TyEnv.init(alloc);
    defer env.deinit();

    const x_name = testName("x", 1);
    const y_name = testName("y", 2);

    try env.bindMono(x_name, con0("Int", 0));

    {
        const scope = try env.enterScope();
        try env.bindMono(y_name, con0("Bool", 1));

        var supply = MetaVarSupply{};
        const y = try env.lookup(y_name.unique, alloc, &supply);
        try testing.expect(y != null);
        scope.exit();
    }

    // After exiting, "y" is gone.
    var supply = MetaVarSupply{};
    const y_gone = try env.lookup(y_name.unique, alloc, &supply);
    try testing.expect(y_gone == null);

    // "x" is still visible.
    const x = try env.lookup(x_name.unique, alloc, &supply);
    try testing.expect(x != null);
}

// ── TyScheme instantiation ─────────────────────────────────────────────

test "TyScheme.instantiate: monomorphic scheme returns body unchanged" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();

    const int_ty = con0("Int", 0);
    const scheme = TyScheme.mono(int_ty);
    var supply = MetaVarSupply{};
    const result = try scheme.instantiate(arena.allocator(), &supply);
    try testing.expect(result.ty == .Con);
    try testing.expectEqualStrings("Int", result.ty.Con.name.base);
}

test "TyScheme.instantiate: polymorphic scheme replaces binder with fresh Meta" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Scheme: forall a. a   (identity-like, binder id = 99)
    const a_ty = HType{ .Rigid = testName("a", 99) };
    const binders = [_]u64{99};
    const scheme = TyScheme{ .binders = &binders, .body = a_ty, .constraints = &.{} };

    var supply = MetaVarSupply{};
    const result = try scheme.instantiate(alloc, &supply);
    // The rigid `a` (id 99) should be replaced with a fresh Meta.
    try testing.expect(result.ty == .Meta);
}

test "TyScheme.instantiate: two instantiations produce distinct metavars" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    const a_ty = HType{ .Rigid = testName("a", 99) };
    const binders = [_]u64{99};
    const scheme = TyScheme{ .binders = &binders, .body = a_ty, .constraints = &.{} };

    var supply = MetaVarSupply{};
    const r1 = try scheme.instantiate(alloc, &supply);
    const r2 = try scheme.instantiate(alloc, &supply);

    try testing.expect(r1.ty == .Meta);
    try testing.expect(r2.ty == .Meta);
    // Each instantiation should yield a distinct metavar ID.
    try testing.expect(r1.ty.Meta.id != r2.ty.Meta.id);
}

test "TyScheme.instantiate: free rigid not in binders is preserved" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Scheme: forall a. b   — `b` (id 100) is free, `a` (id 99) is bound.
    const b_ty = HType{ .Rigid = testName("b", 100) };
    const binders = [_]u64{99};
    const scheme = TyScheme{ .binders = &binders, .body = b_ty, .constraints = &.{} };

    var supply = MetaVarSupply{};
    const result = try scheme.instantiate(alloc, &supply);
    // `b` is free — should remain Rigid.
    try testing.expect(result.ty == .Rigid);
    try testing.expectEqual(@as(u64, 100), result.ty.Rigid.unique.value);
}

test "TyScheme.instantiate: Fun type with binder instantiated correctly" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // Scheme: forall a. a -> Int
    const a_ty = HType{ .Rigid = testName("a", 1) };
    const int_ty = con0("Int", 0);
    const int_ptr = try alloc.create(HType);
    int_ptr.* = int_ty;
    const a_ptr = try alloc.create(HType);
    a_ptr.* = a_ty;
    const fun_ty = HType{ .Fun = .{ .arg = a_ptr, .res = int_ptr } };
    const binders = [_]u64{1};
    const scheme = TyScheme{ .binders = &binders, .body = fun_ty, .constraints = &.{} };

    var supply = MetaVarSupply{};
    const result = try scheme.instantiate(alloc, &supply);
    try testing.expect(result.ty == .Fun);
    // arg should be Meta (was rigid `a`)
    try testing.expect(result.ty.Fun.arg.* == .Meta);
    // res should still be Int
    try testing.expect(result.ty.Fun.res.* == .Con);
    try testing.expectEqualStrings("Int", result.ty.Fun.res.Con.name.base);
}

// ── Built-in environment ───────────────────────────────────────────────

test "initBuiltins: putStrLn is in scope" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var u_supply = UniqueSupply{}; // Starts at 1000

    // Since initBuiltins now uses stable IDs (0-999), it doesn't move the supply.
    try initBuiltins(&env, &u_supply, false);

    try testing.expect(u_supply.next == 1000);

    var mv_supply = MetaVarSupply{};
    const ty = try env.lookup(Known.Fn.putStrLn.unique, alloc, &mv_supply);
    try testing.expect(ty != null);
    try testing.expect(ty.? == .Fun);
}

test "initBuiltins: True and False are bound" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var u_supply = UniqueSupply{};
    try initBuiltins(&env, &u_supply, false);

    var mv_supply = MetaVarSupply{};
    const true_ty = try env.lookup(Known.Con.True.unique, alloc, &mv_supply);
    const false_ty = try env.lookup(Known.Con.False.unique, alloc, &mv_supply);

    try testing.expect(true_ty != null);
    try testing.expect(false_ty != null);
    // Both should be Bool
    try testing.expectEqualStrings("Bool", true_ty.?.Con.name.base);
    try testing.expectEqualStrings("Bool", false_ty.?.Con.name.base);
}

test "initBuiltins: bindings are polymorphic where expected" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var u_supply = UniqueSupply{};
    try initBuiltins(&env, &u_supply, false);

    // We'll just verify that some bindings in the map are polymorphic.
    var it = env.current.bindings.iterator();
    var found_poly = false;
    while (it.next()) |entry| {
        if (entry.value_ptr.binders.len > 0) {
            found_poly = true;
            break;
        }
    }
    try testing.expect(found_poly);
}

test "initBuiltins: seq is polymorphic (#954)" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var u_supply = UniqueSupply{};
    try initBuiltins(&env, &u_supply, false);

    const scheme = env.lookupScheme(Known.Fn.seq.unique) orelse return error.TestUnexpectedResult;
    try testing.expectEqual(@as(usize, 2), scheme.binders.len);
    try testing.expect(scheme.body == .Fun);
    try testing.expect(scheme.body.Fun.res.* == .Fun);

    // seq is suppressed under NoImplicitPrelude.
    var no_prelude_env = try TyEnv.init(alloc);
    defer no_prelude_env.deinit();
    var u_supply2 = UniqueSupply{};
    try initBuiltins(&no_prelude_env, &u_supply2, true);
    try testing.expect(no_prelude_env.lookupScheme(Known.Fn.seq.unique) == null);
}

test "initBuiltins: at least one binder exists" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var env = try TyEnv.init(alloc);
    defer env.deinit();
    var u_supply = UniqueSupply{};
    try initBuiltins(&env, &u_supply, false);

    try testing.expect(env.current.bindings.count() > 0);
}

// ── Leak regression (#496) ─────────────────────────────────────────────

test "TyEnv: init -> initBuiltins -> deinit is leak-free under testing.allocator" {
    // Acceptance test for #496.  No arena wrapper here: the built-in HType
    // trees are owned by the env's private type arena, so `deinit` must
    // reclaim every allocation.  Any leak is reported by the leak-detecting
    // testing allocator.  This also proves there is no use-after-free: the
    // arena teardown never recursively walks shared `*const HType` pointers.
    var env = try TyEnv.init(testing.allocator);
    defer env.deinit();

    var u_supply = UniqueSupply{};
    try initBuiltins(&env, &u_supply, false);

    // Sanity: the prelude bindings were actually installed.
    try testing.expect(env.current.bindings.count() > 0);

    // Deep-walk an arena-allocated built-in body so this also guards against
    // use-after-free, not just leaks.  Instantiating `(:) : forall a. a ->
    // [a] -> [a]` dereferences the `Fun.arg`/`Fun.res` pointers that live in
    // the env's private type arena.
    var scratch = std.heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    var mv_supply = MetaVarSupply{};
    const cons_ty = (try env.lookup(Known.Con.Cons.unique, scratch.allocator(), &mv_supply)).?;
    try testing.expect(cons_ty == .Fun);
}

test "TyEnv: NoImplicitPrelude init -> initBuiltins -> deinit is leak-free" {
    // The wired-in-only path (NoImplicitPrelude) allocates a different subset
    // of HType trees; exercise it too under the leak-detecting allocator.
    var env = try TyEnv.init(testing.allocator);
    defer env.deinit();

    var u_supply = UniqueSupply{};
    try initBuiltins(&env, &u_supply, true);

    try testing.expect(env.current.bindings.count() > 0);

    // As above, deep-walk an arena-allocated body to guard against
    // use-after-free.  `(:)` is a wired-in binding present on this path too.
    var scratch = std.heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    var mv_supply = MetaVarSupply{};
    const cons_ty = (try env.lookup(Known.Con.Cons.unique, scratch.allocator(), &mv_supply)).?;
    try testing.expect(cons_ty == .Fun);
}

test "TyEnv: push/pop and lookup keep the env arena self-contained (no leak)" {
    // Lookups instantiate schemes onto a *caller* allocator (here, a scratch
    // arena), distinct from the env's type arena.  Pushing/popping frames and
    // binding fresh schemes must not leak when run under testing.allocator.
    var scratch = std.heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();

    var env = try TyEnv.init(testing.allocator);
    defer env.deinit();

    var u_supply = UniqueSupply{};
    try initBuiltins(&env, &u_supply, false);

    var mv_supply = MetaVarSupply{};
    // Instantiate a polymorphic built-in (the cons constructor) onto scratch.
    const cons_ty = try env.lookup(Known.Con.Cons.unique, scratch.allocator(), &mv_supply);
    try testing.expect(cons_ty != null);

    // Push an inner frame, bind a nullary type (a stack-resident `Con` that
    // allocates nothing), then pop it.  This checks the frame *bookkeeping*
    // cleanup: `pop` must free the inner frame and its binding map without
    // touching the env's type arena.
    try env.push();
    try env.bindMono(testName("x", 7), conTy(Known.Type.Int));
    env.pop();
}
