//! REPL Protocol Interface
//!
//! Provides structured API for REPL UI layers (CLI and browser/xterm.js).
//! Separates business logic from presentation.

const std = @import("std");
const Allocator = std.mem.Allocator;

const testing_io = testing.io;

const builtin = @import("builtin");
const Session = @import("session.zig").Session;
const grin_ast = @import("../grin/ast.zig");
const is_wasi = builtin.target.os.tag == .wasi;
const tag_registry_mod = if (!is_wasi) @import("../backend/tag_registry.zig") else struct {};
const typequery = @import("typequery.zig");
const Diagnostic = @import("../diagnostics/diagnostic.zig").Diagnostic;

// ── Public Types ──────────────────────────────────────────────────────

/// Response status for protocol operations.
pub const Status = enum {
    /// Successful evaluation with a value.
    success,
    /// Error occurred, diagnostics contain details.
    failed,
    /// Declaration or command that succeeded silently (no value to display).
    silent,
};

/// Structured result from protocol operations.
pub const ProtocolResult = struct {
    /// Operation status.
    status: Status,
    /// Formatted result value (empty for errors and silent operations).
    /// Always session-owned — valid for the session's lifetime. Callers
    /// must not free this.
    value: []const u8,
    /// Diagnostics from the operation (empty on success).
    diagnostics: []const Diagnostic,
};

// ── Tests ─────────────────────────────────────────────────────────────

const testing = std.testing;

test "protocol: ProtocolResult has expected fields" {
    const result = ProtocolResult{
        .status = .success,
        .value = "42",
        .diagnostics = &.{},
    };
    try testing.expectEqual(Status.success, result.status);
    try testing.expectEqualStrings("42", result.value);
}

test "protocol: Status enum has expected variants" {
    try testing.expectEqual(Status.success, Status.success);
    try testing.expectEqual(Status.failed, Status.failed);
    try testing.expectEqual(Status.silent, Status.silent);
}

// ── Operations ────────────────────────────────────────────────────────

/// Evaluate a REPL input through the protocol.
pub fn evaluate(allocator: Allocator, session: *Session, input: []const u8) !ProtocolResult {
    // Delegate to Session.eval which handles expression vs declaration
    const session_result = session.eval(input) catch |err| {
        // On error, return error status with structured diagnostics.
        // Session.eval records execution/JIT failures as diagnostics; if a
        // failure somehow escaped without one, synthesize it here rather
        // than exposing only an @errorName string.
        var diags = session.getDiagnosticsForInput(allocator, input) catch &.{};
        if (diags.len == 0) {
            session.recordRuntimeError(err);
            diags = session.getDiagnosticsForInput(allocator, input) catch &.{};
        }
        if (diags.len > 0) {
            const primary = blk: {
                var chosen = diags[0].message;
                for (diags) |diag| {
                    if (diag.severity == .@"error") chosen = diag.message;
                }
                break :blk chosen;
            };
            return ProtocolResult{
                .status = .failed,
                .value = primary,
                .diagnostics = diags,
            };
        }

        // Last resort (allocation failed while recording): keep the error
        // name so the caller still receives a failure status.
        const msg = std.fmt.allocPrint(session.allocator, "Runtime error: {s} while evaluating: {s}", .{ @errorName(err), input }) catch "evaluation failed";
        return ProtocolResult{
            .status = .failed,
            .value = msg,
            .diagnostics = diags,
        };
    };

    // Success case - determine status based on result value
    const status: Status = if (session_result.value.len > 0) .success else .silent;

    return ProtocolResult{
        .status = status,
        .value = session_result.value,
        .diagnostics = &.{},
    };
}

/// Get diagnostics from the most recent evaluation.
pub fn getDiagnostics(session: *Session) []const Diagnostic {
    return session.last_diagnostics.items;
}

/// Get the type of a REPL expression through the protocol.
pub fn typeOf(allocator: Allocator, session: *Session, input: []const u8) !ProtocolResult {
    const query_result = typequery.typeOf(allocator, session, input) catch |err| {
        // On error, return error status with diagnostics
        const diags = session.getDiagnosticsForInput(allocator, input) catch &.{};

        // Get the first diagnostic's error message (or fall back to error name)
        if (diags.len > 0) {
            return ProtocolResult{
                .status = .failed,
                .value = diags[0].message,
                .diagnostics = diags,
            };
        }

        // Allocate via the session so the string has the same lifetime as
        // all other ProtocolResult.value strings (session-owned, #503).
        const msg = std.fmt.allocPrint(session.allocator, "Type checking failed: {s}", .{@errorName(err)}) catch "type checking failed";
        return ProtocolResult{
            .status = .failed,
            .value = msg,
            .diagnostics = diags,
        };
    };

    // Success case: type query succeeded
    // Note: result.value is session.allocator-allocated memory valid for the lifetime of the session.
    // Diagnostics are owned by session.last_diagnostics.
    return ProtocolResult{
        .status = .success,
        .value = query_result.display, // Full "<expr> :: <type>" string
        .diagnostics = &.{},
    };
}

test "protocol: evaluate returns success for simple expression" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing_io);
    defer session.deinit();

    // Disable show-wrapping: the Zig test runner uses IPC mode (--listen=-)
    // and JIT-compiled putStrLn writes directly to fd 1, corrupting the pipe.
    session.pipeline.enable_show_wrapping = false;

    const result = try evaluate(alloc, &session, "42");

    try testing.expectEqual(Status.success, result.status);
    try testing.expectEqualStrings("42", result.value);
    try testing.expectEqual(@as(usize, 0), result.diagnostics.len);
}

test "protocol: getDiagnostics returns empty slice after evaluation" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing_io);
    defer session.deinit();

    // Disable show-wrapping: IPC mode can't handle JIT fd 1 writes.
    session.pipeline.enable_show_wrapping = false;

    _ = try evaluate(alloc, &session, "42");
    const diags = getDiagnostics(&session);

    try testing.expectEqual(@as(usize, 0), diags.len);
}

test "protocol: evaluate handles errors with diagnostics" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing_io);
    defer session.deinit();

    // Error: undefined variable should return failed status.
    // The returned value is session-owned (allocated via session.allocator)
    // and must not be freed by the caller (#503).
    const result = try evaluate(alloc, &session, "undefined_var");
    try testing.expectEqual(Status.failed, result.status);
}

test "protocol: error result value is session-owned and survives across calls" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing_io);
    defer session.deinit();

    // Disable show-wrapping: IPC mode can't handle JIT fd 1 writes.
    session.pipeline.enable_show_wrapping = false;

    // Trigger an error — the value string must be session-owned (#503).
    const err_result = try evaluate(alloc, &session, "undefined_var");
    try testing.expectEqual(Status.failed, err_result.status);

    // A subsequent evaluation must not invalidate the error
    // value, since both are session-owned with session lifetime.
    const ok_result = try evaluate(alloc, &session, "42");
    try testing.expectEqual(Status.success, ok_result.status);
    try testing.expectEqualStrings("42", ok_result.value);
}

test "protocol: tag space exhaustion surfaces a structured diagnostic (#964)" {
    if (is_wasi) return error.SkipZigTest;

    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var session = try Session.init(alloc, testing_io);
    defer session.deinit();
    session.pipeline.enable_show_wrapping = false;

    const cap: usize = @intCast(tag_registry_mod.TagRegistry.fun_limit - tag_registry_mod.TagRegistry.fun_base);
    var i: usize = 0;
    while (session.engine.registry.fun_tags.count() < cap) : (i += 1) {
        const tag = grin_ast.Tag{
            .tag_type = .Fun,
            .name = .{ .base = "fill", .unique = .{ .value = 700_000 + i } },
        };
        session.engine.registry.register(alloc, tag, 0) catch break;
    }
    try testing.expectEqual(@as(u32, @intCast(cap)), session.engine.registry.fun_tags.count());

    const result = try evaluate(alloc, &session, "zzz x = x");
    try testing.expectEqual(Status.failed, result.status);
    try testing.expect(result.diagnostics.len > 0);
    var found = false;
    for (result.diagnostics) |diag| {
        if (diag.severity == .@"error" and std.mem.indexOf(u8, diag.message, "tag space exhausted") != null) {
            found = true;
            try testing.expectEqual(@import("../diagnostics/diagnostic.zig").DiagnosticCode.runtime_error, diag.code);
        }
    }
    try testing.expect(found);
    try testing.expect(std.mem.indexOf(u8, result.value, "tag space exhausted") != null);
}
