//! Canonical identity of the wired-in `seq` primitive (#954).
//!
//! `seq` is lowered structurally (to a forcing GRIN `Case`) and has
//! non-standard demand behaviour: it forces only its first argument. Both
//! transformations must recognise the *real* `seq`, never any user-defined
//! function that happens to be called `seq`.
//!
//! The identity is resolved from Core, not from source `Name.base` strings:
//!
//!   - `PrimOpRegistry.getName(.seq).unique` is the stable unique the
//!     desugarer stamps on the raw primop application inside the
//!     `foreign import prim "seq"` wrapper.
//!   - `Known.Fn.seq.unique` is the wired-in fallback used when the boot
//!     modules (and therefore the wrapper definitions) are absent.
//!   - A top-level binding that is the direct wrapper around the raw primop
//!     (e.g. `primSeq x y = rawSeq x y`) or a bare alias of a canonical
//!     binding (e.g. GHC.Base's `seq = primSeq`) is added by scanning the
//!     whole-program Core. A user definition that shadows `seq` with its own
//!     implementation does not match either shape and stays ordinary.

const std = @import("std");
const core = @import("ast.zig");
const known = @import("../naming/known.zig");
const primop = @import("../grin/primop.zig");

/// Stable unique of the raw `seq` primop head (see `desugar.zig`).
pub const primop_unique: u64 = primop.PrimOpRegistry.getName(.seq).unique.value;

/// A set of Core uniques that denote the built-in `seq`.
pub const Identity = struct {
    uniques: std.AutoHashMapUnmanaged(u64, void) = .{},

    pub fn deinit(self: *Identity, alloc: std.mem.Allocator) void {
        self.uniques.deinit(alloc);
    }

    pub fn contains(self: *const Identity, unique: u64) bool {
        return self.uniques.contains(unique);
    }

    /// Seed the identity and discover wrapper/alias bindings in `programs`.
    /// Safe to call repeatedly with new modules (REPL pipeline): the scan
    /// reaches a fixpoint over everything seen so far.
    pub fn collectInto(
        self: *Identity,
        alloc: std.mem.Allocator,
        programs: []const core.CoreProgram,
    ) std.mem.Allocator.Error!void {
        try self.uniques.put(alloc, known.Fn.seq.unique.value, {});
        try self.uniques.put(alloc, primop_unique, {});

        var changed = true;
        while (changed) {
            changed = false;
            for (programs) |prog| {
                for (prog.binds) |bind| {
                    switch (bind) {
                        .NonRec => |pair| {
                            if (try self.classify(alloc, pair)) changed = true;
                        },
                        .Rec => |pairs| {
                            for (pairs) |pair| {
                                if (try self.classify(alloc, pair)) changed = true;
                            }
                        },
                    }
                }
            }
        }
    }

    fn classify(self: *Identity, alloc: std.mem.Allocator, pair: core.BindPair) !bool {
        const uid = pair.binder.name.unique.value;
        if (self.uniques.contains(uid)) return false;

        // Direct alias: `seq = primSeq`.
        if (pair.rhs.* == .Var) {
            if (self.uniques.contains(pair.rhs.Var.name.unique.value)) {
                try self.uniques.put(alloc, uid, {});
                return true;
            }
            return false;
        }

        // Direct wrapper: `\x -> \y -> rawSeq x y` (the `foreign import prim
        // "seq"` binding in RHC.Prim).
        var cur = pair.rhs;
        var n_params: usize = 0;
        while (cur.* == .Lam) : (n_params += 1) cur = cur.Lam.body;
        if (n_params < 2) return false;

        var n_args: usize = 0;
        var head = cur;
        while (head.* == .App) : (n_args += 1) head = head.App.fn_expr;
        if (head.* != .Var) return false;
        if (!self.uniques.contains(head.Var.name.unique.value)) return false;
        if (n_args != n_params) return false;
        // The head must be the raw primop itself, not a user function that
        // merely forwards to an already-canonical wrapper: tagging an
        // arbitrary user wrapper as `seq` is unnecessary and could alter
        // its evaluation shape. (Aliases are handled above.)
        if (head.Var.name.unique.value != primop_unique) return false;

        try self.uniques.put(alloc, uid, {});
        return true;
    }
};

/// Convenience constructor that seeds the identity and scans `programs`.
pub fn collect(
    alloc: std.mem.Allocator,
    programs: []const core.CoreProgram,
) std.mem.Allocator.Error!Identity {
    var identity = Identity{};
    errdefer identity.deinit(alloc);
    try identity.collectInto(alloc, programs);
    return identity;
}

// ── Tests ──────────────────────────────────────────────────────────────

const testing = std.testing;

fn testSpan() core.SourceSpan {
    return core.SourceSpan.init(
        core.SourcePos.init(1, 1, 1),
        core.SourcePos.init(1, 1, 1),
    );
}

fn testId(base: []const u8, unique: u64) core.Id {
    return .{
        .name = core.Name{ .base = base, .unique = .{ .value = unique } },
        .ty = .{ .TyCon = .{ .name = core.Name{ .base = "Int", .unique = .{ .value = 0 } }, .args = &.{} } },
        .span = testSpan(),
    };
}

test "seq identity: recognises raw primop, wrapper and alias, ignores shadowing" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    // primSeq x y = rawSeq x y  (wrapper)
    const x = testId("x", 10);
    const y = testId("y", 11);
    const raw_id = testId("seq", primop_unique);
    const raw_x = try alloc.create(core.Expr);
    raw_x.* = .{ .Var = x };
    const raw_y = try alloc.create(core.Expr);
    raw_y.* = .{ .Var = y };
    const raw_head = try alloc.create(core.Expr);
    raw_head.* = .{ .Var = raw_id };
    const app1 = try alloc.create(core.Expr);
    app1.* = .{ .App = .{ .fn_expr = raw_head, .arg = raw_x, .span = testSpan() } };
    const app2 = try alloc.create(core.Expr);
    app2.* = .{ .App = .{ .fn_expr = app1, .arg = raw_y, .span = testSpan() } };
    const lam_y = try alloc.create(core.Expr);
    lam_y.* = .{ .Lam = .{ .binder = y, .body = app2, .span = testSpan() } };
    const lam_x = try alloc.create(core.Expr);
    lam_x.* = .{ .Lam = .{ .binder = x, .body = lam_y, .span = testSpan() } };

    const prim_seq = testId("primSeq", 100);
    const pair_wrapper = core.BindPair{ .binder = prim_seq, .rhs = lam_x };

    // seq = primSeq (alias)
    const seq_binder = testId("seq", 101);
    const alias_rhs = try alloc.create(core.Expr);
    alias_rhs.* = .{ .Var = prim_seq };
    const pair_alias = core.BindPair{ .binder = seq_binder, .rhs = alias_rhs };

    // User shadowing: seq2 x y = x + y (not a wrapper/alias)
    const add_id = testId("add_Int", 200);
    const p = testId("p", 20);
    const q = testId("q", 21);
    const add_head = try alloc.create(core.Expr);
    add_head.* = .{ .Var = add_id };
    const p_var = try alloc.create(core.Expr);
    p_var.* = .{ .Var = p };
    const q_var = try alloc.create(core.Expr);
    q_var.* = .{ .Var = q };
    const add_p = try alloc.create(core.Expr);
    add_p.* = .{ .App = .{ .fn_expr = add_head, .arg = p_var, .span = testSpan() } };
    const add_p_q = try alloc.create(core.Expr);
    add_p_q.* = .{ .App = .{ .fn_expr = add_p, .arg = q_var, .span = testSpan() } };
    const user_lam_q = try alloc.create(core.Expr);
    user_lam_q.* = .{ .Lam = .{ .binder = q, .body = add_p_q, .span = testSpan() } };
    const user_lam_p = try alloc.create(core.Expr);
    user_lam_p.* = .{ .Lam = .{ .binder = p, .body = user_lam_q, .span = testSpan() } };
    const user_seq = testId("seq", 102);
    const pair_user = core.BindPair{ .binder = user_seq, .rhs = user_lam_p };

    const binds = [_]core.Bind{
        .{ .NonRec = pair_wrapper },
        .{ .NonRec = pair_alias },
        .{ .NonRec = pair_user },
    };
    const progs = [_]core.CoreProgram{.{ .data_decls = &.{}, .binds = &binds }};

    var identity = try collect(alloc, &progs);
    defer identity.deinit(alloc);

    try testing.expect(identity.contains(known.Fn.seq.unique.value));
    try testing.expect(identity.contains(primop_unique));
    try testing.expect(identity.contains(prim_seq.name.unique.value));
    try testing.expect(identity.contains(seq_binder.name.unique.value));
    try testing.expect(!identity.contains(user_seq.name.unique.value));
}
