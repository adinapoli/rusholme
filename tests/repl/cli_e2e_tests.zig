//! CLI End-to-End REPL Tests
//!
//! Spawns `rhc repl` as a subprocess and tests the full interactive
//! experience: banner, prompts, command dispatch, expression evaluation,
//! and clean exit.
//!
//! Each test writes a complete stdin script, closes the pipe (causing
//! EOF), then asserts against the collected stdout/stderr. This avoids
//! the fragility of interactive byte-by-byte prompt detection.
//!
//! Multi-input-line tests (define-then-use, multiline blocks,
//! error-then-recovery) are included. The stdin reader is shared across
//! readLineRaw calls so buffered bytes are preserved between lines.
//! See: https://github.com/adinapoli/rusholme/issues/487
//!
//! NOTE: Issue #588 e2e tests (bare instance rejection, instance finding across
//! REPL inputs) require multi-line body and cross-input workflows (class, data,
//! instance, use). Multi-line stdin now works (#487), but these tests need the
//! instance infrastructure to mature first.
//! Unit tests in repl_tests.zig cover the compilation checks.

const std = @import("std");
const builtin = @import("builtin");
const testing = std.testing;
const process = std.process;
const Io = std.Io;
const File = Io.File;

// ── Helpers ───────────────────────────────────────────────────────────────

/// Result of running the REPL with piped input.
const ReplResult = struct {
    stdout: []u8,
    stderr: []u8,
    term: process.Child.Term,

    fn deinit(self: ReplResult, allocator: std.mem.Allocator) void {
        allocator.free(self.stdout);
        allocator.free(self.stderr);
    }
};

/// Spawn `rhc repl`, feed it `input` on stdin, and return collected
/// stdout and stderr after the process exits.
fn runRepl(allocator: std.mem.Allocator, input: []const u8) !ReplResult {
    const io = testing.io;
    const argv = [_][]const u8{ "zig-out/bin/rhc", "repl" };

    var child = try process.spawn(io, .{
        .argv = &argv,
        .stdin = .pipe,
        .stdout = .pipe,
        .stderr = .pipe,
    });
    // If anything goes wrong, kill the child so we don't leak processes.
    errdefer child.kill(io);

    // Write the entire input script to the child's stdin, then close it
    // so the REPL sees EOF and exits its read loop.
    const stdin_file = child.stdin.?;
    stdin_file.writeStreamingAll(io, input) catch {};
    stdin_file.close(io);
    child.stdin = null;

    // Collect stdout and stderr concurrently using the same MultiReader
    // pattern that std.process.run uses internally.
    var multi_reader_buffer: File.MultiReader.Buffer(2) = undefined;
    var multi_reader: File.MultiReader = undefined;
    multi_reader.init(allocator, io, multi_reader_buffer.toStreams(), &.{ child.stdout.?, child.stderr.? });
    defer multi_reader.deinit();

    while (true) {
        multi_reader.fill(64, .none) catch |err| switch (err) {
            error.EndOfStream => break,
            else => |e| return e,
        };
    }

    try multi_reader.checkAnyError();

    const term = try child.wait(io);

    const stdout_slice = try multi_reader.toOwnedSlice(0);
    errdefer allocator.free(stdout_slice);

    const stderr_slice = try multi_reader.toOwnedSlice(1);

    return .{
        .stdout = stdout_slice,
        .stderr = stderr_slice,
        .term = term,
    };
}

/// Spawn `rhc <args...>` (no interactive stdin) and return collected output
/// after the process exits. Used for the non-interactive IR-dump subcommands.
fn runRhc(allocator: std.mem.Allocator, args: []const []const u8) !ReplResult {
    return runExe(allocator, "zig-out/bin/rhc", args, null);
}

/// Spawn `rhc <args...>` with an explicit child environment map. Used to
/// exercise NO_COLOR precedence without mutating the test process env.
fn runRhcWithEnv(
    allocator: std.mem.Allocator,
    args: []const []const u8,
    environ_map: ?*const process.Environ.Map,
) !ReplResult {
    return runExe(allocator, "zig-out/bin/rhc", args, environ_map);
}

/// Spawn `rhc <args...>` with an explicit child environment map and working
/// directory.
fn runRhcWithEnvInDir(
    allocator: std.mem.Allocator,
    args: []const []const u8,
    environ_map: ?*const process.Environ.Map,
    cwd: []const u8,
) !ReplResult {
    const rhc_abs = try Io.Dir.realPathFileAlloc(Io.Dir.cwd(), testing.io, "zig-out/bin/rhc", allocator);
    defer allocator.free(rhc_abs);
    return runExeInDir(allocator, rhc_abs, args, environ_map, cwd);
}

/// Clone the current environment with package-path variables removed so
/// fixture builds cannot inherit developer shell settings (#1050).
fn sanitizedPackageEnv(allocator: std.mem.Allocator) !process.Environ.Map {
    var env = try testing.environ.createMap(allocator);
    errdefer env.deinit();
    _ = env.swapRemove("RHC_PACKAGE_PATH");
    _ = env.swapRemove("GHC_PACKAGE_PATH");
    return env;
}

/// Replace the package-path variables in an explicit child env map so tests
/// do not inherit the developer's shell settings.
fn setPackagePathEnv(env: *process.Environ.Map, rhc: ?[]const u8, ghc: ?[]const u8) !void {
    _ = env.swapRemove("RHC_PACKAGE_PATH");
    _ = env.swapRemove("GHC_PACKAGE_PATH");
    if (rhc) |value| try env.put("RHC_PACKAGE_PATH", value);
    if (ghc) |value| try env.put("GHC_PACKAGE_PATH", value);
}

/// Spawn a compiled program with no arguments and collect its output.
fn runProgram(allocator: std.mem.Allocator, exe: []const u8) !ReplResult {
    return runExe(allocator, exe, &.{}, null);
}

/// Spawn `exe <args...>` with stdin closed and return collected output after
/// the process exits.
fn runExe(
    allocator: std.mem.Allocator,
    exe: []const u8,
    args: []const []const u8,
    environ_map: ?*const process.Environ.Map,
) !ReplResult {
    return runExeInDir(allocator, exe, args, environ_map, null);
}

fn runExeInDir(
    allocator: std.mem.Allocator,
    exe: []const u8,
    args: []const []const u8,
    environ_map: ?*const process.Environ.Map,
    cwd: ?[]const u8,
) !ReplResult {
    const io = testing.io;

    var argv: std.ArrayListUnmanaged([]const u8) = .empty;
    defer argv.deinit(allocator);
    try argv.append(allocator, exe);
    try argv.appendSlice(allocator, args);

    const child_cwd: process.Child.Cwd = if (cwd) |path| .{ .path = path } else .inherit;
    var child = try process.spawn(io, .{
        .argv = argv.items,
        .cwd = child_cwd,
        .environ_map = environ_map,
        .stdin = .pipe,
        .stdout = .pipe,
        .stderr = .pipe,
    });
    errdefer child.kill(io);

    // These commands read no stdin; close it immediately so they never block.
    child.stdin.?.close(io);
    child.stdin = null;

    var multi_reader_buffer: File.MultiReader.Buffer(2) = undefined;
    var multi_reader: File.MultiReader = undefined;
    multi_reader.init(allocator, io, multi_reader_buffer.toStreams(), &.{ child.stdout.?, child.stderr.? });
    defer multi_reader.deinit();

    while (true) {
        multi_reader.fill(64, .none) catch |err| switch (err) {
            error.EndOfStream => break,
            else => |e| return e,
        };
    }
    try multi_reader.checkAnyError();

    const term = try child.wait(io);
    const stdout_slice = try multi_reader.toOwnedSlice(0);
    errdefer allocator.free(stdout_slice);
    const stderr_slice = try multi_reader.toOwnedSlice(1);

    return .{ .stdout = stdout_slice, .stderr = stderr_slice, .term = term };
}

/// Assert that `haystack` contains `needle`. On failure, prints both
/// for easier debugging.
fn expectContains(haystack: []const u8, needle: []const u8) !void {
    if (std.mem.indexOf(u8, haystack, needle) == null) {
        std.debug.print(
            "Expected output to contain: '{s}'\nActual output ({d} bytes): '{s}'\n",
            .{ needle, haystack.len, haystack },
        );
        return error.TestExpectedContains;
    }
}

/// Resolve the absolute path of a `testing.tmpDir` directory.
fn tmpDirPath(allocator: std.mem.Allocator, tmp: *std.testing.TmpDir) ![]const u8 {
    const path_z = try Io.Dir.realPathFileAlloc(tmp.dir, testing.io, ".", allocator);
    defer allocator.free(path_z);
    return allocator.dupe(u8, path_z);
}

/// Assert that `relative_path` is a directory containing exactly `expected`
/// files (no subdirectories or unexpected boot-package artifacts).
fn expectDirectoryFilesExact(
    tmp: *std.testing.TmpDir,
    relative_path: []const u8,
    expected: []const []const u8,
) !void {
    const io = testing.io;
    var dir = try tmp.dir.openDir(io, relative_path, .{ .iterate = true });
    defer dir.close(io);

    var count: usize = 0;
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind != .file) {
            std.debug.print("unexpected non-file entry '{s}' in {s}\n", .{ entry.name, relative_path });
            return error.TestUnexpectedResult;
        }
        var found = false;
        for (expected) |name| {
            if (std.mem.eql(u8, entry.name, name)) {
                found = true;
                break;
            }
        }
        if (!found) {
            std.debug.print("unexpected entry '{s}' in {s}\n", .{ entry.name, relative_path });
            return error.TestUnexpectedResult;
        }
        count += 1;
    }
    if (count != expected.len) {
        std.debug.print(
            "directory {s} has {d} entries, expected {d}\n",
            .{ relative_path, count, expected.len },
        );
        return error.TestUnexpectedResult;
    }
}

/// Strip ANSI CSI escape sequences (`ESC [ ... final-byte`) from `text`.
fn stripAnsi(allocator: std.mem.Allocator, text: []const u8) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);

    var i: usize = 0;
    while (i < text.len) {
        if (text[i] == 0x1b and i + 1 < text.len and text[i + 1] == '[') {
            i += 2;
            while (i < text.len) {
                const b = text[i];
                i += 1;
                if (b >= 0x40 and b <= 0x7e) break;
            }
        } else {
            try out.append(allocator, text[i]);
            i += 1;
        }
    }
    return out.toOwnedSlice(allocator);
}

// ── Tests ─────────────────────────────────────────────────────────────────

test "cli e2e: banner on startup" {
    const result = try runRepl(testing.allocator, "");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "Rusholme REPL v0.1.0");
    try expectContains(result.stdout, "Type :help for available commands, :quit to exit.");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: prompt appears after banner" {
    const result = try runRepl(testing.allocator, "");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "rusholme> ");
}

test "cli e2e: evaluate integer expression" {
    const result = try runRepl(testing.allocator, "42\n");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "42");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: evaluate boolean True" {
    const result = try runRepl(testing.allocator, "True\n");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "True");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: evaluate boolean False" {
    const result = try runRepl(testing.allocator, "False\n");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "False");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: evaluate string literal" {
    const result = try runRepl(testing.allocator, "\"hello\"\n");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "\"hello\"");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: :help command" {
    const result = try runRepl(testing.allocator, ":help\n");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "Available commands");
    try expectContains(result.stdout, ":quit");
    try expectContains(result.stdout, ":load");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: :quit exits cleanly" {
    const result = try runRepl(testing.allocator, ":quit\n");
    defer result.deinit(testing.allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: :q shorthand exits cleanly" {
    const result = try runRepl(testing.allocator, ":q\n");
    defer result.deinit(testing.allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: EOF exits cleanly" {
    // Empty input means immediate EOF on stdin.
    const result = try runRepl(testing.allocator, "");
    defer result.deinit(testing.allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: unknown command produces message" {
    const result = try runRepl(testing.allocator, ":bogus\n");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "Unknown command");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: error output goes to stderr" {
    const result = try runRepl(testing.allocator, "undefined_xyz\n");
    defer result.deinit(testing.allocator);

    // Errors should appear on stderr, not stdout.
    try expectContains(result.stderr, "error");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: entering multiline mode shows multiline prompt" {
    // Send just :{ followed by a line, then EOF.
    // The REPL enters multiline mode and shows the multiline prompt.
    const result = try runRepl(testing.allocator, ":{" ++ "\n");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "rusholme| ");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: function declaration is silent" {
    const result = try runRepl(testing.allocator, "f x = x\n");
    defer result.deinit(testing.allocator);

    // A declaration should produce no output between the prompts.
    // The stdout should be: banner + prompt + prompt (no value printed).
    const banner_end = std.mem.indexOf(u8, result.stdout, "rusholme> ") orelse
        return error.TestExpectedContains;
    const after_first_prompt = banner_end + "rusholme> ".len;
    const second_prompt = std.mem.indexOf(u8, result.stdout[after_first_prompt..], "rusholme> ");

    // If there's a second prompt immediately (or with just whitespace), the
    // declaration was silent.
    if (second_prompt) |offset| {
        const between = std.mem.trim(u8, result.stdout[after_first_prompt .. after_first_prompt + offset], " \t\n\r");
        try testing.expectEqualStrings("", between);
    }
    // If there's no second prompt, the REPL exited after the declaration,
    // which is also acceptable (EOF after one input).
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: :type shows error diagnostics on type error (#514)" {
    // When :type encounters a type error, it should show the actual
    // type error diagnostics, not a generic "Failed to compile" message.
    // This test verifies that diagnostics are captured and rendered.
    const result = try runRepl(testing.allocator, ":type undefinedVar\n");
    defer result.deinit(testing.allocator);

    // Should show a specific error about the undefined variable,
    // not just "Failed to compile expression for type query"
    try expectContains(result.stderr, "variable not in scope");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

// ── Multi-line stdin tests (unblocked by #487) ────────────────────────────

test "cli e2e: define-then-use across two lines" {
    // Define a function on one line, then call it on the next.
    // This is the canonical test for the #487 fix: the second line must
    // be read in full, not with its leading byte dropped.
    const result = try runRepl(testing.allocator, "double x = x + x\ndouble 21\n");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "42");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: two consecutive expressions" {
    // Evaluate two expressions in sequence. Both values should appear.
    const result = try runRepl(testing.allocator, "42\n43\n");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "42");
    try expectContains(result.stdout, "43");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: multiline block evaluates expression" {
    // Enter a multiline block with :{ ... :} and evaluate it.
    const input = ":{\n" ++ "1 + 2\n" ++ ":}\n";
    const result = try runRepl(testing.allocator, input);
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "3");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: error-then-recovery" {
    // First line triggers an error (undefined variable), second line
    // evaluates successfully. The REPL should recover from the error.
    const result = try runRepl(testing.allocator, "undefined_xyz\n99\n");
    defer result.deinit(testing.allocator);

    try expectContains(result.stderr, "error");
    try expectContains(result.stdout, "99");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: three consecutive expressions" {
    // Verify no byte dropping across three lines.
    const result = try runRepl(testing.allocator, "10\n20\n30\n");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "10");
    try expectContains(result.stdout, "20");
    try expectContains(result.stdout, "30");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: lazy function arguments do not evaluate unused arguments (#517)" {
    // myConst x _ = x
    // myConst 42 0
    //
    // The second argument is unused. With lazy evaluation, it should
    // never be forced. We use a simple unused-arg pattern here.
    const input = "myConst x _ = x\nmyConst 42 0\n";
    const result = try runRepl(testing.allocator, input);
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "42");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: nested lazy function calls work correctly (#517)" {
    // wrap x = x
    // apply x = wrap (wrap x)
    // apply 42
    //
    // Nested lazy thunks should force correctly, returning 42.
    const input = "wrap x = x\napply x = wrap (wrap x)\napply 42\n";
    const result = try runRepl(testing.allocator, input);
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "42");
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "cli e2e: partial application arguments are lazy (#546)" {
    // add x y = x + y
    // addOne = add 1
    // addOne 41
    //
    // The partial application `add 1` produces a PAP. Applying it to
    // 41 should yield 42.
    //
    // No longer blocked on multi-line stdin (#487, now fixed).
    // Blocked on JIT partial application support: the `addOne = add 1`
    // declaration produces an unknown_func symbol that the JIT cannot resolve.
    // tracked in: https://github.com/adinapoli/rusholme/issues/546
    return;
}

test "cli e2e: over-saturated application arguments are lazy (#546)" {
    // myConst x _ = x
    // apply f x = f x
    // apply myConst 99 0
    //
    // Over-saturated calls chain through apply. The unused argument
    // should not cause issues with lazy evaluation.
    //
    // No longer blocked on multi-line stdin (#487, now fixed).
    // Blocked on over-saturated application handling in the JIT backend.
    // tracked in: https://github.com/adinapoli/rusholme/issues/546
    return;
}

// ── `rhc parse` syntax highlighting (#144) ────────────────────────────────

test "cli e2e: rhc parse defaults to plain output on a pipe" {
    const result = try runRhc(testing.allocator, &.{ "parse", "tests/golden/ghc_005_simple_function.hs" });
    defer result.deinit(testing.allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
    try testing.expect(std.mem.indexOfScalar(u8, result.stdout, 0x1b) == null);
    try expectContains(result.stdout, "module Ghc005SimpleFunction where");
}

test "cli e2e: rhc parse --color always emits ANSI that strips to plain output" {
    const always = try runRhc(testing.allocator, &.{
        "parse", "--color", "always", "tests/golden/ghc_005_simple_function.hs",
    });
    defer always.deinit(testing.allocator);
    const never = try runRhc(testing.allocator, &.{
        "parse", "--color", "never", "tests/golden/ghc_005_simple_function.hs",
    });
    defer never.deinit(testing.allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 0 }, always.term);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, never.term);
    try expectContains(always.stdout, "\x1b[");
    try expectContains(always.stdout, "\x1b[1;34mmodule\x1b[0m");
    try expectContains(always.stdout, "\x1b[1;36mInt\x1b[0m");
    try expectContains(always.stdout, "\x1b[1;33m\"hello\"\x1b[0m");

    const stripped = try stripAnsi(testing.allocator, always.stdout);
    defer testing.allocator.free(stripped);
    try testing.expectEqualStrings(never.stdout, stripped);
}

test "cli e2e: rhc parse --color never suppresses ANSI on a pipe" {
    const result = try runRhc(testing.allocator, &.{
        "parse", "--color", "never", "tests/golden/ghc_005_simple_function.hs",
    });
    defer result.deinit(testing.allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
    try testing.expect(std.mem.indexOfScalar(u8, result.stdout, 0x1b) == null);
    try expectContains(result.stdout, "module Ghc005SimpleFunction where");
}

test "cli e2e: rhc parse --color always highlights list syntax and escaped literals" {
    const source =
        "module Highlight where\n\n" ++
        "f :: [Int] -> [Int]\n" ++
        "f xs = xs\n\n" ++
        "xs = [x]\n\n" ++
        "x = \"\xc3\xa9\"\n";

    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(testing.io, .{ .sub_path = "highlight.hs", .data = source });
    const path = try std.fmt.allocPrint(
        testing.allocator,
        ".zig-cache/tmp/{s}/highlight.hs",
        .{tmp.sub_path},
    );
    defer testing.allocator.free(path);

    const always = try runRhc(testing.allocator, &.{ "parse", "--color", "always", path });
    defer always.deinit(testing.allocator);
    const never = try runRhc(testing.allocator, &.{ "parse", "--color", "never", path });
    defer never.deinit(testing.allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 0 }, always.term);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, never.term);

    // List syntax with identifier elements and numeric string escapes must
    // both stay highlighted instead of falling back to plain output.
    try expectContains(always.stdout, "[\x1b[1;36mInt\x1b[0m]");
    try expectContains(always.stdout, "xs \x1b[1;35m=\x1b[0m [x]");
    try expectContains(always.stdout, "\x1b[1;33m\"\\195\\169\"\x1b[0m");

    const stripped = try stripAnsi(testing.allocator, always.stdout);
    defer testing.allocator.free(stripped);
    try testing.expectEqualStrings(never.stdout, stripped);
}

test "cli e2e: rhc parse --no-color suppresses ANSI on a pipe" {
    const result = try runRhc(testing.allocator, &.{
        "parse", "--no-color", "tests/golden/ghc_005_simple_function.hs",
    });
    defer result.deinit(testing.allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
    try testing.expect(std.mem.indexOfScalar(u8, result.stdout, 0x1b) == null);
    try expectContains(result.stdout, "module Ghc005SimpleFunction where");
}

test "cli e2e: rhc parse rejects combining --color and --no-color" {
    const result = try runRhc(testing.allocator, &.{
        "parse", "--color", "always", "--no-color", "tests/golden/ghc_005_simple_function.hs",
    });
    defer result.deinit(testing.allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 1 }, result.term);
    try expectContains(result.stderr, "--color and --no-color cannot be used together");
}

test "cli e2e: rhc parse rejects an invalid --color value" {
    const result = try runRhc(testing.allocator, &.{
        "parse", "--color", "sometimes", "tests/golden/ghc_005_simple_function.hs",
    });
    defer result.deinit(testing.allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 1 }, result.term);
    try expectContains(result.stderr, "unknown color mode");
    try expectContains(result.stderr, "Valid modes: auto, always, never");
}

test "cli e2e: rhc parse --color always overrides NO_COLOR=1 and NO_COLOR=" {
    const args = &.{ "parse", "--color", "always", "tests/golden/ghc_005_simple_function.hs" };

    var no_color_set = process.Environ.Map.init(testing.allocator);
    defer no_color_set.deinit();
    try no_color_set.put("NO_COLOR", "1");
    const with_set = try runRhcWithEnv(testing.allocator, args, &no_color_set);
    defer with_set.deinit(testing.allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, with_set.term);
    try expectContains(with_set.stdout, "\x1b[1;34mmodule\x1b[0m");

    var no_color_empty = process.Environ.Map.init(testing.allocator);
    defer no_color_empty.deinit();
    try no_color_empty.put("NO_COLOR", "");
    const with_empty = try runRhcWithEnv(testing.allocator, args, &no_color_empty);
    defer with_empty.deinit(testing.allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, with_empty.term);
    try expectContains(with_empty.stdout, "\x1b[1;34mmodule\x1b[0m");
}

test "cli e2e: other subcommands reject --color" {
    const subcommands = [_][]const u8{ "check", "core", "grin", "ll", "build", "repl" };
    for (subcommands) |subcmd| {
        const result = try runRhc(testing.allocator, &.{ subcmd, "--color", "always" });
        defer result.deinit(testing.allocator);

        try testing.expectEqual(process.Child.Term{ .exited = 1 }, result.term);
        try expectContains(result.stderr, "--color");
    }
}

// ── IR-dump subcommands load the full boot Prelude (#867) ─────────────────

test "cli e2e: rhc core resolves the full Prelude (show/++) — #867" {
    // e2e_show_basic uses `show` (defined in GHC.Base, re-exported by Prelude).
    // Before #867 the dump path only loaded lib/Prelude.hs, leaving `show`
    // unbound; `rhc core` aborted instead of dumping Core.
    const result = try runRhc(testing.allocator, &.{ "core", "tests/e2e/e2e_show_basic.hs" });
    defer result.deinit(testing.allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
    try expectContains(result.stdout, "Core Program");
}

test "cli e2e: rhc grin resolves the full Prelude (show/++) — #867" {
    const result = try runRhc(testing.allocator, &.{ "grin", "tests/e2e/e2e_show_basic.hs" });
    defer result.deinit(testing.allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
    try expectContains(result.stdout, "GRIN Program");
}

test "cli e2e: Data.List (++) works with Data.Char import in boot stack (#973)" {
    // Data.List imports Data.Char.isSpace; if the boot stack silently drops
    // Data.List, `(++)` disappears and the REPL reports `unknown operator`.
    const result = try runRepl(testing.allocator, "\"a\" ++ \"b\"\n");
    defer result.deinit(testing.allocator);

    try expectContains(result.stdout, "\"ab\"");
    try testing.expect(std.mem.indexOf(u8, result.stderr, "unknown operator") == null);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

// ── Multi-module builds ──────────────────────────────────────────────────

test "cli e2e: two modules with an instance at the same line/column — #962" {
    // Helper.hs and Main.hs both declare an `Ord` instance starting at line
    // 12, column 1.  Instances were matched on line and column alone, so
    // `Ord Foo`'s superclass slot took the evidence for `Eq (Wrap a)` — whose
    // context is a dictionary parameter that does not exist in Main — and the
    // link failed with `undefined reference to dict$Eq_0`.
    //
    // The single-file e2e harness cannot express this, so it lives here.
    const dir = "tests/multi_module/mm001_instance_span";
    const result = try runRhc(testing.allocator, &.{
        "build",
        dir ++ "/Helper.hs",
        dir ++ "/Main.hs",
        "-o",
        "zig-out/mm001_instance_span",
    });
    defer result.deinit(testing.allocator);

    if (result.term.exited != 0) {
        std.debug.print(
            "rhc build failed ({any})\nstdout: {s}\nstderr: {s}\n",
            .{ result.term, result.stdout, result.stderr },
        );
        return error.TestUnexpectedResult;
    }

    const run = try runProgram(testing.allocator, "zig-out/mm001_instance_span");
    defer run.deinit(testing.allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    // Verified against ghc -O2.
    try testing.expectEqualStrings("True\nFalse\nTrue\nGT\n", run.stdout);
}

// ── Import specification filtering (#823) ────────────────────────────────

test "cli e2e: import specs #823 — Shape(C1) imports C1 and prints True" {
    const dir = "tests/multi_module/mm002_import_tycon_sub";
    const result = try runRhc(testing.allocator, &.{
        "build",
        dir ++ "/Lib.hs",
        dir ++ "/Main.hs",
        "-o",
        "zig-out/mm002_import_tycon_sub",
    });
    defer result.deinit(testing.allocator);

    if (result.term.exited != 0) {
        std.debug.print(
            "rhc build failed ({any})\nstdout: {s}\nstderr: {s}\n",
            .{ result.term, result.stdout, result.stderr },
        );
        return error.TestUnexpectedResult;
    }

    const run = try runProgram(testing.allocator, "zig-out/mm002_import_tycon_sub");
    defer run.deinit(testing.allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings("True\n", run.stdout);
}

test "cli e2e: import specs #823 — Shape(C1) rejects C2" {
    const dir = "tests/multi_module/mm003_import_tycon_sub_rejected";
    const result = try runRhc(testing.allocator, &.{
        "build",
        dir ++ "/Lib.hs",
        dir ++ "/Main.hs",
        "-o",
        "zig-out/mm003_import_tycon_sub_rejected",
    });
    defer result.deinit(testing.allocator);

    try testing.expect(result.term.exited != 0);
    try expectContains(result.stderr, "C2");
    try expectContains(result.stderr, "not in scope");
}

test "cli e2e: import specs #823 — hiding (Shape) keeps constructors in scope" {
    const dir = "tests/multi_module/mm004_import_hiding_shape";
    const result = try runRhc(testing.allocator, &.{
        "build",
        dir ++ "/Lib.hs",
        dir ++ "/Main.hs",
        "-o",
        "zig-out/mm004_import_hiding_shape",
    });
    defer result.deinit(testing.allocator);
    if (result.term.exited != 0) {
        std.debug.print("rhc build failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ result.term, result.stdout, result.stderr });
        return error.TestUnexpectedResult;
    }
    const run = try runProgram(testing.allocator, "zig-out/mm004_import_hiding_shape");
    defer run.deinit(testing.allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings("C1 ok\n", run.stdout);
}

test "cli e2e: import specs #823 — hiding (MyClass) keeps methods in scope" {
    const dir = "tests/multi_module/mm005_import_hiding_class";
    const result = try runRhc(testing.allocator, &.{
        "build",
        dir ++ "/Lib.hs",
        dir ++ "/Main.hs",
        "-o",
        "zig-out/mm005_import_hiding_class",
    });
    defer result.deinit(testing.allocator);
    if (result.term.exited != 0) {
        std.debug.print("rhc build failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ result.term, result.stdout, result.stderr });
        return error.TestUnexpectedResult;
    }
    const run = try runProgram(testing.allocator, "zig-out/mm005_import_hiding_class");
    defer run.deinit(testing.allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings("True\n", run.stdout);
}

test "cli e2e: import specs #823 — import Class(myMethod) works" {
    const dir = "tests/multi_module/mm008_import_class_method";
    const result = try runRhc(testing.allocator, &.{
        "build",
        dir ++ "/Lib.hs",
        dir ++ "/Main.hs",
        "-o",
        "zig-out/mm008_import_class_method",
    });
    defer result.deinit(testing.allocator);
    if (result.term.exited != 0) {
        std.debug.print("rhc build failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ result.term, result.stdout, result.stderr });
        return error.TestUnexpectedResult;
    }
    const run = try runProgram(testing.allocator, "zig-out/mm008_import_class_method");
    defer run.deinit(testing.allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings("True\n", run.stdout);
}

fn expectRhcBuildError(stderr: []const u8, exit_code: u8, needle: []const u8) !void {
    if (exit_code == 0) {
        std.debug.print("expected rhc build to fail, stderr: {s}\n", .{stderr});
        return error.TestUnexpectedResult;
    }
    try expectContains(stderr, needle);
    try expectContains(stderr, "E003");
    if (std.mem.indexOf(u8, stderr, "renamer bug") != null) {
        std.debug.print("unexpected internal typechecker error:\n{s}\n", .{stderr});
        return error.TestUnexpectedResult;
    }
}

test "cli e2e: import specs #823 — import T does not bring constructor T into scope" {
    const dir = "tests/multi_module/mm006_import_shared_name_rejected";
    const result = try runRhc(testing.allocator, &.{
        "build",
        dir ++ "/Lib.hs",
        dir ++ "/Main.hs",
        "-o",
        "zig-out/mm006_import_shared_name_rejected",
    });
    defer result.deinit(testing.allocator);
    const code: u8 = switch (result.term) {
        .exited => |c| c,
        else => 1,
    };
    try expectRhcBuildError(result.stderr, code, "T");
}

test "cli e2e: import specs #823 — bare data-constructor import rejected" {
    const dir = "tests/multi_module/mm007_import_bare_con_rejected";
    const result = try runRhc(testing.allocator, &.{
        "build",
        dir ++ "/Lib.hs",
        dir ++ "/Main.hs",
        "-o",
        "zig-out/mm007_import_bare_con_rejected",
    });
    defer result.deinit(testing.allocator);
    const code: u8 = switch (result.term) {
        .exited => |c| c,
        else => 1,
    };
    try expectRhcBuildError(result.stderr, code, "C1");
}

test "cli e2e: import specs #823 — Prelude hiding (putStrLn) rejected" {
    const result = try runRhc(testing.allocator, &.{
        "build",
        "tests/multi_module/mm009_prelude_hiding_putstrln/Main.hs",
        "-o",
        "zig-out/mm009_prelude_hiding_putstrln",
    });
    defer result.deinit(testing.allocator);
    const code: u8 = switch (result.term) {
        .exited => |c| c,
        else => 1,
    };
    try expectRhcBuildError(result.stderr, code, "putStrLn");
}

test "cli e2e: import specs #823 — import Prelude () rejects wired-in names" {
    const result = try runRhc(testing.allocator, &.{
        "build",
        "tests/multi_module/mm010_prelude_empty/Main.hs",
        "-o",
        "zig-out/mm010_prelude_empty",
    });
    defer result.deinit(testing.allocator);
    const code: u8 = switch (result.term) {
        .exited => |c| c,
        else => 1,
    };
    try expectRhcBuildError(result.stderr, code, "putStrLn");
}

test "cli e2e: import specs #823 — Prelude hiding (map) rejected" {
    const result = try runRhc(testing.allocator, &.{
        "build",
        "tests/multi_module/mm011_prelude_hiding_map/Main.hs",
        "-o",
        "zig-out/mm011_prelude_hiding_map",
    });
    defer result.deinit(testing.allocator);
    const code: u8 = switch (result.term) {
        .exited => |c| c,
        else => 1,
    };
    try expectRhcBuildError(result.stderr, code, "map");
}

test "cli e2e: import specs #823 — explicit Prelude import list works" {
    const result = try runRhc(testing.allocator, &.{
        "build",
        "tests/multi_module/mm012_prelude_explicit_list/Main.hs",
        "-o",
        "zig-out/mm012_prelude_explicit_list",
    });
    defer result.deinit(testing.allocator);
    if (result.term.exited != 0) {
        std.debug.print("rhc build failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ result.term, result.stdout, result.stderr });
        return error.TestUnexpectedResult;
    }
    const run = try runProgram(testing.allocator, "zig-out/mm012_prelude_explicit_list");
    defer run.deinit(testing.allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings("[2,3]\n", run.stdout);
}

test "cli e2e: import specs #823 — do block rejects hidden >>= with E003" {
    const result = try runRhc(testing.allocator, &.{
        "build",
        "tests/multi_module/mm013_prelude_do_missing_bind/Main.hs",
        "-o",
        "zig-out/mm013_prelude_do_missing_bind",
    });
    defer result.deinit(testing.allocator);
    const code: u8 = switch (result.term) {
        .exited => |c| c,
        else => 1,
    };
    try expectRhcBuildError(result.stderr, code, ">>=");
}

test "cli e2e: import specs #823 — qualified Prelude rejects unqualified names" {
    const result = try runRhc(testing.allocator, &.{
        "build",
        "tests/multi_module/mm014_qualified_prelude/Main.hs",
        "-o",
        "zig-out/mm014_qualified_prelude",
    });
    defer result.deinit(testing.allocator);
    const code: u8 = switch (result.term) {
        .exited => |c| c,
        else => 1,
    };
    try expectRhcBuildError(result.stderr, code, "putStrLn");
}

test "cli e2e: import specs #823 — rhc check rejects hidden Prelude name" {
    const result = try runRhc(testing.allocator, &.{ "check", "tests/multi_module/mm009_prelude_hiding_putstrln/Main.hs" });
    defer result.deinit(testing.allocator);
    const code: u8 = switch (result.term) {
        .exited => |c| c,
        else => 1,
    };
    try expectRhcBuildError(result.stderr, code, "putStrLn");
    try expectContains(result.stderr, "mm009_prelude_hiding_putstrln/Main.hs:8:");
    try expectContains(result.stderr, "main = putStrLn \"hidden\"");
}

test "cli e2e: import specs #823 — rhc check accepts explicit Prelude import list" {
    const result = try runRhc(testing.allocator, &.{ "check", "tests/multi_module/mm012_prelude_explicit_list/Main.hs" });
    defer result.deinit(testing.allocator);
    if (result.term.exited != 0) {
        std.debug.print("rhc check failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ result.term, result.stdout, result.stderr });
        return error.TestUnexpectedResult;
    }
    try expectContains(result.stdout, "main :: ");
    try testing.expectEqualStrings("", result.stderr);
}

test "cli e2e: import specs #823 — rhc ll rejects hidden Prelude name" {
    const result = try runRhc(testing.allocator, &.{ "ll", "tests/multi_module/mm009_prelude_hiding_putstrln/Main.hs" });
    defer result.deinit(testing.allocator);
    const code: u8 = switch (result.term) {
        .exited => |c| c,
        else => 1,
    };
    try expectRhcBuildError(result.stderr, code, "putStrLn");
    try expectContains(result.stderr, "mm009_prelude_hiding_putstrln/Main.hs:8:");
    try expectContains(result.stderr, "main = putStrLn \"hidden\"");
}

test "cli e2e: import specs #823 — rhc ll accepts explicit Prelude import list" {
    const result = try runRhc(testing.allocator, &.{ "ll", "tests/multi_module/mm012_prelude_explicit_list/Main.hs" });
    defer result.deinit(testing.allocator);
    if (result.term.exited != 0) {
        std.debug.print("rhc ll failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ result.term, result.stdout, result.stderr });
        return error.TestUnexpectedResult;
    }
    try expectContains(result.stdout, "define ");
}

test "cli e2e: import specs #823 — operator method sublist import works" {
    const dir = "tests/multi_module/mm015_import_operator_method";
    const result = try runRhc(testing.allocator, &.{
        "build",
        dir ++ "/Lib.hs",
        dir ++ "/Main.hs",
        "-o",
        "zig-out/mm015_import_operator_method",
    });
    defer result.deinit(testing.allocator);
    if (result.term.exited != 0) {
        std.debug.print("rhc build failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ result.term, result.stdout, result.stderr });
        return error.TestUnexpectedResult;
    }
    const run = try runProgram(testing.allocator, "zig-out/mm015_import_operator_method");
    defer run.deinit(testing.allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings("True\n", run.stdout);
}

// ── GHC/Cabal-compatible CLI surface (#1029) ───────────────────────────────

test "cli e2e: ghc compat query flags" {
    const allocator = testing.allocator;

    const numeric = try runRhc(allocator, &.{"--numeric-version"});
    defer numeric.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, numeric.term);
    try testing.expectEqualStrings("0.1.0\n", numeric.stdout);
    try testing.expectEqualStrings("", numeric.stderr);

    const languages = try runRhc(allocator, &.{ "-package-env=-", "--supported-languages" });
    defer languages.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, languages.term);
    try testing.expect(std.mem.startsWith(u8, languages.stdout, "Haskell2010\n"));
    try expectContains(languages.stdout, "NoImplicitPrelude\n");
    try expectContains(languages.stdout, "OverloadedStrings\n");
    try expectContains(languages.stdout, "ScopedTypeVariables\n");
    try expectContains(languages.stdout, "TypeApplications\n");
    try testing.expectEqualStrings("", languages.stderr);

    const extensions = try runRhc(allocator, &.{"--supported-extensions"});
    defer extensions.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, extensions.term);
    try testing.expectEqualStrings(languages.stdout, extensions.stdout);
    try testing.expectEqualStrings("", extensions.stderr);

    const libdir = try runRhc(allocator, &.{ "-package-env=-", "--print-libdir", "-hide-all-packages" });
    defer libdir.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, libdir.term);
    try testing.expect(libdir.stdout.len > 1);
    try testing.expect(libdir.stdout[libdir.stdout.len - 1] == '\n');
    try testing.expectEqualStrings("", libdir.stderr);

    const global_db = try runRhc(allocator, &.{ "-package-env=-", "--print-global-package-db" });
    defer global_db.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, global_db.term);
    try testing.expect(global_db.stdout.len > 1);
    try testing.expect(global_db.stdout[global_db.stdout.len - 1] == '\n');
    try testing.expectEqualStrings("", global_db.stderr);

    const options = try runRhc(allocator, &.{"--show-options"});
    defer options.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, options.term);
    try expectContains(options.stdout, "--make\n");
    try expectContains(options.stdout, "-O2\n");
    try expectContains(options.stdout, "-package-db\n");
    try expectContains(options.stdout, "-no-global-package-db\n");
    try expectContains(options.stdout, "-c\n");
    try expectContains(options.stdout, "-I\n");
    try expectContains(options.stdout, "-optP\n");
    try testing.expect(std.mem.indexOf(u8, options.stdout, "-cpp") == null);
    try testing.expect(std.mem.indexOf(u8, options.stdout, "-XCPP") == null);
    try expectContains(options.stdout, "-XHaskell2010\n");
    try expectContains(options.stdout, "-XNoImplicitPrelude\n");
    try expectContains(options.stdout, "-XOverloadedStrings\n");
    try expectContains(options.stdout, "-XScopedTypeVariables\n");
    try expectContains(options.stdout, "-XTypeApplications\n");
    try testing.expectEqualStrings("", options.stderr);
}

test "cli e2e: ghc compat --info is a Read-able association list" {
    const allocator = testing.allocator;
    const result = try runRhc(allocator, &.{ "-package-env=-", "--info" });
    defer result.deinit(allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
    try testing.expectEqualStrings("", result.stderr);
    try testing.expect(result.stdout.len > 2);
    try testing.expectEqual(@as(u8, '['), result.stdout[0]);
    const trimmed = std.mem.trimEnd(u8, result.stdout, "\r\n");
    try testing.expectEqual(@as(u8, ']'), trimmed[trimmed.len - 1]);
    try expectContains(result.stdout, "(\"GHC version\",\"0.1.0\")");
    try expectContains(result.stdout, "(\"Project Unit Id\",\"rhc-0.1.0\")");
    try expectContains(result.stdout, "(\"Target platform\",\"");
    try expectContains(result.stdout, "-unknown-");
    try expectContains(result.stdout, "(\"C compiler command\",\"cc\")");
    try expectContains(result.stdout, "(\"C compiler flags\",\"\")");
    try expectContains(result.stdout, "(\"C++ compiler command\",\"c++\")");
    try expectContains(result.stdout, "(\"C++ compiler flags\",\"\")");
    try expectContains(result.stdout, "(\"C compiler link flags\",\"\")");
    try expectContains(result.stdout, "(\"ld command\",\"ld\")");
    try expectContains(result.stdout, "(\"ld flags\",\"\")");
    try expectContains(result.stdout, "(\"ar command\",\"ar\")");
    try expectContains(result.stdout, "(\"strip command\",\"strip\")");
    try expectContains(result.stdout, "(\"Have interpreter\",\"NO\")");
    try expectContains(result.stdout, "(\"Support Backpack\",\"NO\")");
    try expectContains(result.stdout, "(\"Uses unit IDs\",\"YES\")");
    try expectContains(result.stdout, "(\"RTS ways\",\"v\")");
    try expectContains(result.stdout, "(\"LibDir\",\"");
    try expectContains(result.stdout, "(\"Global Package DB\",\"");
    try testing.expect(std.mem.indexOfScalar(u8, result.stdout, '\n') == result.stdout.len - 1);
}

test "cli e2e: ghc compat response-file --make builds runnable executable" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.createDirPath(io, "app");
    try tmp.dir.createDirPath(io, "pkgdb");
    try tmp.dir.writeFile(io, .{
        .sub_path = "Helper.hs",
        .data = "module Helper where\n\ngreeting = \"ghc-compat-ok\"\n",
    });
    try tmp.dir.writeFile(io, .{
        .sub_path = "app/Main.hs",
        .data = "module Main where\n\nimport Helper\n\nmain :: IO ()\nmain = putStrLn greeting\n",
    });

    const main_path = try std.fs.path.join(allocator, &.{ dir, "app", "Main.hs" });
    defer allocator.free(main_path);
    const app_dir = try std.fs.path.join(allocator, &.{ dir, "app" });
    defer allocator.free(app_dir);
    const build_dir = try std.fs.path.join(allocator, &.{ dir, "build" });
    defer allocator.free(build_dir);
    const pkgdb_dir = try std.fs.path.join(allocator, &.{ dir, "pkgdb" });
    defer allocator.free(pkgdb_dir);
    const include_dir = try std.fs.path.join(allocator, &.{ dir, "include" });
    defer allocator.free(include_dir);
    const ghc_options = try std.fs.path.join(allocator, &.{ dir, "ghc-options" });
    defer allocator.free(ghc_options);
    const bin_path = try std.fs.path.join(allocator, &.{ dir, "app-bin" });
    defer allocator.free(bin_path);

    var rsp_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer rsp_buf.deinit(allocator);
    try rsp_buf.appendSlice(allocator, "-package-env=-\n--make\n-fbuilding-cabal-package\n-O\n-static\n");
    try rsp_buf.print(allocator, "-outputdir {s}\n-odir {s}\n-hidir {s}\n-hiedir {s}\n-stubdir {s}\n", .{ build_dir, build_dir, build_dir, build_dir, build_dir });
    try rsp_buf.print(allocator, "-i\n-i{s}\n-i{s}\n-I{s}\n-optP-include\n-optP{s}\n", .{ app_dir, dir, include_dir, ghc_options });
    try rsp_buf.appendSlice(allocator, "-this-unit-id main-1.0\n-hide-all-packages\n-Wmissing-home-modules\n-no-user-package-db\n");
    try rsp_buf.print(allocator, "-package-db {s}\n-package-id base-0.1.0\n-XHaskell2010\n{s}\nHelper\n-o {s}\n", .{ pkgdb_dir, main_path, bin_path });
    try tmp.dir.writeFile(io, .{ .sub_path = "cabal.rsp", .data = rsp_buf.items });

    const rsp_path = try std.fs.path.join(allocator, &.{ dir, "cabal.rsp" });
    defer allocator.free(rsp_path);
    const rsp_arg = try std.fmt.allocPrint(allocator, "@{s}", .{rsp_path});
    defer allocator.free(rsp_arg);

    const result = try runRhc(allocator, &.{rsp_arg});
    defer result.deinit(allocator);
    if (result.term.exited != 0) {
        std.debug.print("rhc @cabal.rsp failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ result.term, result.stdout, result.stderr });
        return error.TestUnexpectedResult;
    }

    const run = try runProgram(allocator, bin_path);
    defer run.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings("ghc-compat-ok\n", run.stdout);

    try tmp.dir.access(io, "build/Main.bc", .{});
    try tmp.dir.access(io, "build/Helper.bc", .{});
}

fn expectGhcCompatBuildOutputWithEnv(
    allocator: std.mem.Allocator,
    build_args: []const []const u8,
    environ_map: ?*const process.Environ.Map,
    exe: []const u8,
    expected_stdout: []const u8,
) !void {
    const build = try runRhcWithEnv(allocator, build_args, environ_map);
    defer build.deinit(allocator);
    switch (build.term) {
        .exited => |code| if (code != 0) {
            std.debug.print("rhc build failed for {any} (exit {d})\nstdout: {s}\nstderr: {s}\n", .{ build_args, code, build.stdout, build.stderr });
            return error.TestUnexpectedResult;
        },
        else => {
            std.debug.print("rhc build terminated abnormally for {any}: {any}\nstderr: {s}\n", .{ build_args, build.term, build.stderr });
            return error.TestUnexpectedResult;
        },
    }

    const run = try runProgram(allocator, exe);
    defer run.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings(expected_stdout, run.stdout);
}

test "cli e2e: ghc compat package-db stack flags resolve ordered package databases" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.createDirPath(io, "lib1");
    try tmp.dir.createDirPath(io, "lib2");
    try tmp.dir.createDirPath(io, "lib3");
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{
        .sub_path = "lib1/Lib.hs",
        .data = "module Lib where\n\nvalue = \"first-db\"\n",
    });
    try tmp.dir.writeFile(io, .{
        .sub_path = "lib2/Lib.hs",
        .data = "module Lib where\n\nvalue = \"second-db\"\n",
    });
    try tmp.dir.writeFile(io, .{
        .sub_path = "lib3/Lib.hs",
        .data = "module Lib where\n\nvalue = \"user-db\"\n",
    });
    try tmp.dir.writeFile(io, .{
        .sub_path = "src/Main.hs",
        .data = "module Main where\n\nimport Lib\n\nmain :: IO ()\nmain = putStrLn value\n",
    });

    const lib1_src = try std.fs.path.join(allocator, &.{ dir, "lib1", "Lib.hs" });
    defer allocator.free(lib1_src);
    const lib2_src = try std.fs.path.join(allocator, &.{ dir, "lib2", "Lib.hs" });
    defer allocator.free(lib2_src);
    const lib3_src = try std.fs.path.join(allocator, &.{ dir, "lib3", "Lib.hs" });
    defer allocator.free(lib3_src);
    const main_path = try std.fs.path.join(allocator, &.{ dir, "src", "Main.hs" });
    defer allocator.free(main_path);
    const db1 = try std.fs.path.join(allocator, &.{ dir, "db1" });
    defer allocator.free(db1);
    const db2 = try std.fs.path.join(allocator, &.{ dir, "db2" });
    defer allocator.free(db2);

    const lib_dbs = [_]struct { src: []const u8, db: []const u8, rhi: []const u8, bc: []const u8 }{
        .{ .src = lib1_src, .db = db1, .rhi = "db1/Lib.rhi", .bc = "db1/Lib.bc" },
        .{ .src = lib2_src, .db = db2, .rhi = "db2/Lib.rhi", .bc = "db2/Lib.bc" },
    };
    var fixture_env = try sanitizedPackageEnv(allocator);
    defer fixture_env.deinit();
    for (lib_dbs) |lib| {
        const compile = try runRhcWithEnv(allocator, &.{ "-package-env=-", "-c", "-outputdir", lib.db, "-O0", lib.src }, &fixture_env);
        defer compile.deinit(allocator);
        if (compile.term.exited != 0) {
            std.debug.print("rhc -c failed for {s} ({any})\nstdout: {s}\nstderr: {s}\n", .{ lib.src, compile.term, compile.stdout, compile.stderr });
            return error.TestUnexpectedResult;
        }
        try tmp.dir.access(io, lib.rhi, .{});
        try tmp.dir.access(io, lib.bc, .{});
    }

    const home_dir = try std.fs.path.join(allocator, &.{ dir, "home" });
    defer allocator.free(home_dir);
    const platform_tag = try std.fmt.allocPrint(allocator, "{s}-{s}-0.1.0", .{
        @tagName(builtin.cpu.arch),
        @tagName(builtin.os.tag),
    });
    defer allocator.free(platform_tag);
    const user_db_rel = try std.fmt.allocPrint(allocator, "home/.rhc/store/{s}", .{platform_tag});
    defer allocator.free(user_db_rel);
    const user_db = try std.fs.path.join(allocator, &.{ dir, user_db_rel });
    defer allocator.free(user_db);
    try tmp.dir.createDirPath(io, user_db_rel);

    var user_env = try sanitizedPackageEnv(allocator);
    defer user_env.deinit();
    try user_env.put("HOME", home_dir);

    const user_compile = try runRhcWithEnv(allocator, &.{ "-package-env=-", "-c", "-outputdir", user_db, "-O0", lib3_src }, &user_env);
    defer user_compile.deinit(allocator);
    if (user_compile.term.exited != 0) {
        std.debug.print("rhc -c failed for user store ({any})\nstdout: {s}\nstderr: {s}\n", .{ user_compile.term, user_compile.stdout, user_compile.stderr });
        return error.TestUnexpectedResult;
    }
    const user_rhi_rel = try std.fs.path.join(allocator, &.{ user_db_rel, "Lib.rhi" });
    defer allocator.free(user_rhi_rel);
    const user_bc_rel = try std.fs.path.join(allocator, &.{ user_db_rel, "Lib.bc" });
    defer allocator.free(user_bc_rel);
    try tmp.dir.access(io, user_rhi_rel, .{});
    try tmp.dir.access(io, user_bc_rel, .{});

    const exe_second = try std.fs.path.join(allocator, &.{ dir, "exe-second" });
    defer allocator.free(exe_second);
    const exe_first = try std.fs.path.join(allocator, &.{ dir, "exe-first" });
    defer allocator.free(exe_first);
    const exe_user_shadow = try std.fs.path.join(allocator, &.{ dir, "exe-user-shadow" });
    defer allocator.free(exe_user_shadow);
    const exe_user_removed = try std.fs.path.join(allocator, &.{ dir, "exe-user-removed" });
    defer allocator.free(exe_user_removed);
    const exe_user_readded = try std.fs.path.join(allocator, &.{ dir, "exe-user-readded" });
    defer allocator.free(exe_user_readded);
    const exe_cleared = try std.fs.path.join(allocator, &.{ dir, "exe-cleared" });
    defer allocator.free(exe_cleared);

    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make",
        "-package-env=-",
        "-clear-package-db",
        "-package-db",
        db1,
        "-package-db",
        db2,
        "-O0",
        main_path,
        "-o",
        exe_second,
    }, &fixture_env, exe_second, "second-db\n");

    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make",
        "-package-env=-",
        "-clear-package-db",
        "-package-db",
        db2,
        "-package-db",
        db1,
        "-O0",
        main_path,
        "-o",
        exe_first,
    }, &fixture_env, exe_first, "first-db\n");

    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make",
        "-package-env=-",
        "-clear-package-db",
        "-package-db",
        db1,
        "-user-package-db",
        "-O0",
        main_path,
        "-o",
        exe_user_shadow,
    }, &user_env, exe_user_shadow, "user-db\n");

    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make",
        "-package-env=-",
        "-clear-package-db",
        "-package-db",
        db1,
        "-user-package-db",
        "-no-user-package-db",
        "-O0",
        main_path,
        "-o",
        exe_user_removed,
    }, &user_env, exe_user_removed, "first-db\n");

    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make",
        "-package-env=-",
        "-clear-package-db",
        "-package-db",
        db1,
        "-user-package-db",
        "-no-user-package-db",
        "-user-package-db",
        "-O0",
        main_path,
        "-o",
        exe_user_readded,
    }, &user_env, exe_user_readded, "user-db\n");

    const cleared = try runRhcWithEnv(allocator, &.{
        "--make",
        "-package-env=-",
        "-package-db",
        db1,
        "-clear-package-db",
        "-global-package-db",
        "-O0",
        main_path,
        "-o",
        exe_cleared,
    }, &fixture_env);
    defer cleared.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, cleared.term);
    try expectContains(cleared.stderr, "Lib");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "exe-cleared", .{}));
}

test "cli e2e: ghc compat package-path env and -no-global-package-db" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.createDirPath(io, "lib1");
    try tmp.dir.createDirPath(io, "lib2");
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{
        .sub_path = "lib1/Lib.hs",
        .data = "module Lib where\n\nvalue = \"first-db\"\n",
    });
    try tmp.dir.writeFile(io, .{
        .sub_path = "lib2/Lib.hs",
        .data = "module Lib where\n\nvalue = \"second-db\"\n",
    });
    try tmp.dir.writeFile(io, .{
        .sub_path = "src/Main.hs",
        .data = "module Main where\n\nimport Lib\n\nmain :: IO ()\nmain = putStrLn value\n",
    });

    const lib1_src = try std.fs.path.join(allocator, &.{ dir, "lib1", "Lib.hs" });
    defer allocator.free(lib1_src);
    const lib2_src = try std.fs.path.join(allocator, &.{ dir, "lib2", "Lib.hs" });
    defer allocator.free(lib2_src);
    const main_path = try std.fs.path.join(allocator, &.{ dir, "src", "Main.hs" });
    defer allocator.free(main_path);
    const db1 = try std.fs.path.join(allocator, &.{ dir, "db1" });
    defer allocator.free(db1);
    const db2 = try std.fs.path.join(allocator, &.{ dir, "db2" });
    defer allocator.free(db2);

    const libs = [_]struct { src: []const u8, db: []const u8, rhi: []const u8, bc: []const u8 }{
        .{ .src = lib1_src, .db = db1, .rhi = "db1/Lib.rhi", .bc = "db1/Lib.bc" },
        .{ .src = lib2_src, .db = db2, .rhi = "db2/Lib.rhi", .bc = "db2/Lib.bc" },
    };
    var env = try sanitizedPackageEnv(allocator);
    defer env.deinit();
    for (libs) |lib| {
        const compile = try runRhcWithEnv(allocator, &.{ "-package-env=-", "-c", "-outputdir", lib.db, "-O0", lib.src }, &env);
        defer compile.deinit(allocator);
        if (compile.term.exited != 0) {
            std.debug.print("rhc -c failed for {s} ({any})\nstdout: {s}\nstderr: {s}\n", .{ lib.src, compile.term, compile.stdout, compile.stderr });
            return error.TestUnexpectedResult;
        }
        try tmp.dir.access(io, lib.rhi, .{});
        try tmp.dir.access(io, lib.bc, .{});
    }

    const sep: u8 = if (builtin.os.tag == .windows) ';' else ':';
    const db1_db2 = try std.fmt.allocPrint(allocator, "{s}{c}{s}", .{ db1, sep, db2 });
    defer allocator.free(db1_db2);
    const db2_db1 = try std.fmt.allocPrint(allocator, "{s}{c}{s}", .{ db2, sep, db1 });
    defer allocator.free(db2_db1);
    const db2_trailing = try std.fmt.allocPrint(allocator, "{s}{c}", .{ db2, sep });
    defer allocator.free(db2_trailing);

    // GHC_PACKAGE_PATH entries are ordered top-to-bottom (first wins).
    try setPackagePathEnv(&env, null, db1_db2);
    const exe_env_first = try std.fs.path.join(allocator, &.{ dir, "exe-env-first" });
    defer allocator.free(exe_env_first);
    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make", "-O0", main_path, "-o", exe_env_first,
    }, &env, exe_env_first, "first-db\n");

    try setPackagePathEnv(&env, null, db2_db1);
    const exe_env_second = try std.fs.path.join(allocator, &.{ dir, "exe-env-second" });
    defer allocator.free(exe_env_second);
    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make", "-O0", main_path, "-o", exe_env_second,
    }, &env, exe_env_second, "second-db\n");

    // RHC_PACKAGE_PATH takes precedence over GHC_PACKAGE_PATH.
    try setPackagePathEnv(&env, db2, db1);
    const exe_rhc_precedence = try std.fs.path.join(allocator, &.{ dir, "exe-rhc-precedence" });
    defer allocator.free(exe_rhc_precedence);
    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make", "-O0", main_path, "-o", exe_rhc_precedence,
    }, &env, exe_rhc_precedence, "second-db\n");

    // Even an empty RHC_PACKAGE_PATH overrides GHC_PACKAGE_PATH: POSIX maps the
    // empty value to "." and replaces the default stack, so db1 is not loaded.
    // Run from a clean cwd so "." cannot discover nested legacy flat artifacts
    // (the test tree's own temp DBs live under the worktree .zig-cache).
    try tmp.dir.createDirPath(io, "clean-cwd");
    const clean_cwd = try std.fs.path.join(allocator, &.{ dir, "clean-cwd" });
    defer allocator.free(clean_cwd);
    try setPackagePathEnv(&env, "", db1);
    const exe_empty_rhc = try std.fs.path.join(allocator, &.{ dir, "exe-empty-rhc" });
    defer allocator.free(exe_empty_rhc);
    const empty_rhc = try runRhcWithEnvInDir(allocator, &.{
        "--make", "-O0", main_path, "-o", exe_empty_rhc,
    }, &env, clean_cwd);
    defer empty_rhc.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, empty_rhc.term);
    try testing.expectEqual(@as(usize, 0), empty_rhc.stdout.len);
    try expectContains(empty_rhc.stderr, "Lib");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "exe-empty-rhc", .{}));

    // Explicit -package-db pushes after env entries, so it shadows them.
    try setPackagePathEnv(&env, null, db1);
    const exe_cli_shadows = try std.fs.path.join(allocator, &.{ dir, "exe-cli-shadows" });
    defer allocator.free(exe_cli_shadows);
    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make", "-package-db", db2, "-O0", main_path, "-o", exe_cli_shadows,
    }, &env, exe_cli_shadows, "second-db\n");

    try setPackagePathEnv(&env, null, db2);
    const exe_cli_first = try std.fs.path.join(allocator, &.{ dir, "exe-cli-first" });
    defer allocator.free(exe_cli_first);
    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make", "-package-db", db1, "-O0", main_path, "-o", exe_cli_first,
    }, &env, exe_cli_first, "first-db\n");

    // A trailing separator appends the default global DB below env entries.
    try setPackagePathEnv(&env, null, db2_trailing);
    const exe_trailing = try std.fs.path.join(allocator, &.{ dir, "exe-trailing" });
    defer allocator.free(exe_trailing);
    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make", "-O0", main_path, "-o", exe_trailing,
    }, &env, exe_trailing, "second-db\n");

    // -clear-package-db clears env-derived entries and suppresses validation.
    const bad_env_db = try std.fs.path.join(allocator, &.{ dir, "missing-env-db" });
    defer allocator.free(bad_env_db);
    try setPackagePathEnv(&env, null, bad_env_db);
    const exe_cleared = try std.fs.path.join(allocator, &.{ dir, "exe-cleared-env" });
    defer allocator.free(exe_cleared);
    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make", "-clear-package-db", "-package-db", db1, "-O0", main_path, "-o", exe_cleared,
    }, &env, exe_cleared, "first-db\n");

    // -no-global-package-db is accepted alongside env-seeded databases.
    // Removal of every `.global` entry and re-addition via a later
    // -global-package-db are asserted in the unit test
    // "ghc_compat: parseDriverArgs handles -no-global-package-db sequentially".
    try setPackagePathEnv(&env, null, db1);
    const exe_no_global = try std.fs.path.join(allocator, &.{ dir, "exe-no-global" });
    defer allocator.free(exe_no_global);
    try expectGhcCompatBuildOutputWithEnv(allocator, &.{
        "--make", "-no-global-package-db", "-O0", main_path, "-o", exe_no_global,
    }, &env, exe_no_global, "first-db\n");

    // Missing env DB: structured diagnostic, empty stdout, no executable.
    try setPackagePathEnv(&env, null, bad_env_db);
    const exe_missing_env = try std.fs.path.join(allocator, &.{ dir, "exe-missing-env" });
    defer allocator.free(exe_missing_env);
    const missing_env = try runRhcWithEnv(allocator, &.{
        "--make", "-O0", main_path, "-o", exe_missing_env,
    }, &env);
    defer missing_env.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, missing_env.term);
    try testing.expectEqual(@as(usize, 0), missing_env.stdout.len);
    const expected_missing = try std.fmt.allocPrint(
        allocator,
        "rhc: package database '{s}' from GHC_PACKAGE_PATH does not exist\n",
        .{bad_env_db},
    );
    defer allocator.free(expected_missing);
    try testing.expectEqualStrings(expected_missing, missing_env.stderr);
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "exe-missing-env", .{}));

    // Regular-file env DB: single-file package databases are rejected eagerly.
    try tmp.dir.writeFile(io, .{ .sub_path = "not-a-db", .data = "not a directory\n" });
    const file_db = try std.fs.path.join(allocator, &.{ dir, "not-a-db" });
    defer allocator.free(file_db);
    try setPackagePathEnv(&env, file_db, null);
    const exe_file_env = try std.fs.path.join(allocator, &.{ dir, "exe-file-env" });
    defer allocator.free(exe_file_env);
    const file_env = try runRhcWithEnv(allocator, &.{
        "--make", "-O0", main_path, "-o", exe_file_env,
    }, &env);
    defer file_env.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, file_env.term);
    try testing.expectEqual(@as(usize, 0), file_env.stdout.len);
    const expected_file = try std.fmt.allocPrint(
        allocator,
        "rhc: package database '{s}' from RHC_PACKAGE_PATH is not a directory (single-file package databases are not supported)\n",
        .{file_db},
    );
    defer allocator.free(expected_file);
    try testing.expectEqualStrings(expected_file, file_env.stderr);
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "exe-file-env", .{}));
}

test "cli e2e: ghc compat cwd flat package DB preserves cached artifacts" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.createDirPath(io, "lib");
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{
        .sub_path = "lib/Lib.hs",
        .data = "module Lib where\n\nvalue = \"cwd-db\"\n",
    });
    try tmp.dir.writeFile(io, .{
        .sub_path = "src/Main.hs",
        .data = "module Main where\n\nimport Lib\n\nmain :: IO ()\nmain = putStrLn value\n",
    });
    const lib_src = try std.fs.path.join(allocator, &.{ dir, "lib", "Lib.hs" });
    defer allocator.free(lib_src);
    const main_path = try std.fs.path.join(allocator, &.{ dir, "src", "Main.hs" });
    defer allocator.free(main_path);
    const db = try std.fs.path.join(allocator, &.{ dir, "db" });
    defer allocator.free(db);

    var env = try sanitizedPackageEnv(allocator);
    defer env.deinit();

    const compile = try runRhcWithEnv(allocator, &.{ "-package-env=-", "-c", "-outputdir", db, "-O0", lib_src }, &env);
    defer compile.deinit(allocator);
    if (compile.term.exited != 0) {
        std.debug.print("rhc -c failed for {s} ({any})\nstdout: {s}\nstderr: {s}\n", .{ lib_src, compile.term, compile.stdout, compile.stderr });
        return error.TestUnexpectedResult;
    }
    try tmp.dir.access(io, "db/Lib.rhi", .{});
    try tmp.dir.access(io, "db/Lib.bc", .{});

    const lib_rhi_before = try tmp.dir.readFileAlloc(io, "db/Lib.rhi", allocator, .limited(16 * 1024 * 1024));
    defer allocator.free(lib_rhi_before);
    const lib_bc_before = try tmp.dir.readFileAlloc(io, "db/Lib.bc", allocator, .limited(16 * 1024 * 1024));
    defer allocator.free(lib_bc_before);

    const cached_artifacts = struct {
        fn expectUnchanged(
            tmp_dir: *std.testing.TmpDir,
            alloc: std.mem.Allocator,
            test_io: Io,
            rhi_before: []const u8,
            bc_before: []const u8,
        ) !void {
            const rhi_after = try std.Io.Dir.readFileAlloc(tmp_dir.dir, test_io, "db/Lib.rhi", alloc, .limited(16 * 1024 * 1024));
            defer alloc.free(rhi_after);
            if (rhi_after.len != rhi_before.len or !std.mem.eql(u8, rhi_after, rhi_before)) {
                std.debug.print("db/Lib.rhi changed: {d} -> {d} bytes\n", .{ rhi_before.len, rhi_after.len });
                return error.TestUnexpectedResult;
            }
            const bc_after = try std.Io.Dir.readFileAlloc(tmp_dir.dir, test_io, "db/Lib.bc", alloc, .limited(16 * 1024 * 1024));
            defer alloc.free(bc_after);
            if (bc_after.len != bc_before.len or !std.mem.eql(u8, bc_after, bc_before)) {
                std.debug.print("db/Lib.bc changed: {d} -> {d} bytes\n", .{ bc_before.len, bc_after.len });
                return error.TestUnexpectedResult;
            }
        }
    };

    if (builtin.os.tag != .windows) {
        const missing_ghc = try std.fs.path.join(allocator, &.{ dir, "missing-ghc-db" });
        defer allocator.free(missing_ghc);
        const exe_rhc_empty = try std.fs.path.join(allocator, &.{ dir, "exe-rhc-empty" });
        defer allocator.free(exe_rhc_empty);
        const exe_ghc_empty = try std.fs.path.join(allocator, &.{ dir, "exe-ghc-empty" });
        defer allocator.free(exe_ghc_empty);
        // POSIX empty values map to `.`: RHC_PACKAGE_PATH="" wins over a bad
        // GHC_PACKAGE_PATH and loads the flat DB from the current directory.
        try setPackagePathEnv(&env, "", missing_ghc);
        const rhc_empty = try runRhcWithEnvInDir(allocator, &.{
            "--make", "-O0", main_path, "-o", exe_rhc_empty,
        }, &env, db);
        defer rhc_empty.deinit(allocator);
        if (rhc_empty.term.exited != 0) {
            std.debug.print("rhc cwd build failed with empty RHC_PACKAGE_PATH ({any})\nstdout: {s}\nstderr: {s}\n", .{ rhc_empty.term, rhc_empty.stdout, rhc_empty.stderr });
            return error.TestUnexpectedResult;
        }
        const run_rhc = try runProgram(allocator, exe_rhc_empty);
        defer run_rhc.deinit(allocator);
        try testing.expectEqual(process.Child.Term{ .exited = 0 }, run_rhc.term);
        try testing.expectEqualStrings("cwd-db\n", run_rhc.stdout);
        try cached_artifacts.expectUnchanged(&tmp, allocator, io, lib_rhi_before, lib_bc_before);

        try setPackagePathEnv(&env, null, "");
        const ghc_empty = try runRhcWithEnvInDir(allocator, &.{
            "--make", "-O0", main_path, "-o", exe_ghc_empty,
        }, &env, db);
        defer ghc_empty.deinit(allocator);
        if (ghc_empty.term.exited != 0) {
            std.debug.print("rhc cwd build failed with empty GHC_PACKAGE_PATH ({any})\nstdout: {s}\nstderr: {s}\n", .{ ghc_empty.term, ghc_empty.stdout, ghc_empty.stderr });
            return error.TestUnexpectedResult;
        }
        const run_ghc = try runProgram(allocator, exe_ghc_empty);
        defer run_ghc.deinit(allocator);
        try testing.expectEqual(process.Child.Term{ .exited = 0 }, run_ghc.term);
        try testing.expectEqualStrings("cwd-db\n", run_ghc.stdout);
        try cached_artifacts.expectUnchanged(&tmp, allocator, io, lib_rhi_before, lib_bc_before);
    }

    // Explicit `-package-db .` from the cwd DB with compile-only emission into
    // a separate outputdir: cached Lib must not be re-emitted there, and the
    // DB artifacts stay untouched.
    try setPackagePathEnv(&env, null, null);
    const out_dir = try std.fs.path.join(allocator, &.{ dir, "out" });
    defer allocator.free(out_dir);
    const c_result = try runRhcWithEnvInDir(allocator, &.{
        "-clear-package-db", "-package-db", ".", "-c", "-outputdir", out_dir, "-O0", main_path,
    }, &env, db);
    defer c_result.deinit(allocator);
    if (c_result.term.exited != 0) {
        std.debug.print("rhc -c cwd build failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ c_result.term, c_result.stdout, c_result.stderr });
        return error.TestUnexpectedResult;
    }
    try tmp.dir.access(io, "out/Main.bc", .{});
    try tmp.dir.access(io, "out/Main.rhi", .{});
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "out/Lib.bc", .{}));
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "out/Lib.rhi", .{}));
    try cached_artifacts.expectUnchanged(&tmp, allocator, io, lib_rhi_before, lib_bc_before);

    // Building from a separate cwd with the DB passed by path must not emit
    // spurious cached-module artifacts into the cwd.
    try tmp.dir.createDirPath(io, "work");
    const work = try std.fs.path.join(allocator, &.{ dir, "work" });
    defer allocator.free(work);
    const exe_work = try std.fs.path.join(allocator, &.{ dir, "exe-work" });
    defer allocator.free(exe_work);
    const work_build = try runRhcWithEnvInDir(allocator, &.{
        "-clear-package-db", "-package-db", db, "--make", "-O0", main_path, "-o", exe_work,
    }, &env, work);
    defer work_build.deinit(allocator);
    if (work_build.term.exited != 0) {
        std.debug.print("rhc work-cwd build failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ work_build.term, work_build.stdout, work_build.stderr });
        return error.TestUnexpectedResult;
    }
    const run_work = try runProgram(allocator, exe_work);
    defer run_work.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run_work.term);
    try testing.expectEqualStrings("cwd-db\n", run_work.stdout);
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "work/Lib.bc", .{}));
    try cached_artifacts.expectUnchanged(&tmp, allocator, io, lib_rhi_before, lib_bc_before);
}

test "cli e2e: ghc compat -user-package-db fails when HOME is unset" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "module Main where\n\nmain :: IO ()\nmain = putStrLn \"ok\"\n",
    });
    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);
    const exe_path = try std.fs.path.join(allocator, &.{ dir, "exe-home-unset" });
    defer allocator.free(exe_path);

    var env = try testing.environ.createMap(allocator);
    defer env.deinit();
    _ = env.swapRemove("HOME");

    const result = try runRhcWithEnv(allocator, &.{
        "--make",
        "-package-env=-",
        "-clear-package-db",
        "-user-package-db",
        "-package-db",
        dir,
        "-O0",
        main_path,
        "-o",
        exe_path,
    }, &env);
    defer result.deinit(allocator);

    try testing.expectEqual(process.Child.Term{ .exited = 1 }, result.term);
    try testing.expectEqual(@as(usize, 0), result.stdout.len);
    try testing.expectEqualStrings(
        "rhc: cannot resolve user package database: HOME is not set\n",
        result.stderr,
    );
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "exe-home-unset", .{}));
}

test "cli e2e: ghc compat -c emits artifacts without linking" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "module Main where\n\nmain :: IO ()\nmain = putStrLn \"compiled-only\"\n",
    });
    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);
    const out_dir = try std.fs.path.join(allocator, &.{ dir, "out" });
    defer allocator.free(out_dir);

    const result = try runRhc(allocator, &.{ "-package-env=-", "-c", "-outputdir", out_dir, "-O0", main_path });
    defer result.deinit(allocator);
    if (result.term.exited != 0) {
        std.debug.print("rhc -c failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ result.term, result.stdout, result.stderr });
        return error.TestUnexpectedResult;
    }
    try tmp.dir.access(io, "out/Main.bc", .{});
    try tmp.dir.access(io, "out/Main.rhi", .{});
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "Main", .{}));

    const out_exe = try std.fs.path.join(allocator, &.{ dir, "should-not-exist" });
    defer allocator.free(out_exe);
    const conflict = try runRhc(allocator, &.{ "-c", "-o", out_exe, main_path });
    defer conflict.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, conflict.term);
    try expectContains(conflict.stderr, "-o");
    try expectContains(conflict.stderr, "-c");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "should-not-exist", .{}));

    try tmp.dir.writeFile(io, .{ .sub_path = "probe.c", .data = "int main(void) { return 0; }\n" });
    const c_path = try std.fs.path.join(allocator, &.{ dir, "probe.c" });
    defer allocator.free(c_path);
    const foreign_out = try std.fs.path.join(allocator, &.{ dir, "foreign-out" });
    defer allocator.free(foreign_out);
    const c_result = try runRhc(allocator, &.{ "-c", "-outputdir", foreign_out, c_path });
    defer c_result.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, c_result.term);
    try expectContains(c_result.stderr, "C/C++ source input");
    try expectContains(c_result.stderr, "probe.c");
    try expectContains(c_result.stderr, "only Haskell source files (.hs) are supported");
    try expectContains(c_result.stderr, "rhc does not compile C/C++ code");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "foreign-out", .{}));
}

test "cli e2e: ghc compat rejects CPP activation" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "module Main where\n\nmain :: IO ()\nmain = putStrLn \"cpp-never\"\n",
    });
    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);

    const cpp_out = try std.fs.path.join(allocator, &.{ dir, "out-cpp" });
    defer allocator.free(cpp_out);
    const cpp = try runRhc(allocator, &.{ "--make", "-cpp", main_path, "-o", cpp_out });
    defer cpp.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, cpp.term);
    try testing.expectEqualStrings("", cpp.stdout);
    try expectContains(cpp.stderr, "unsupported option '-cpp'");
    try expectContains(cpp.stderr, "CPP preprocessing is not supported");
    try expectContains(cpp.stderr, "rhc does not run a C preprocessor");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "out-cpp", .{}));

    const xcpp_out = try std.fs.path.join(allocator, &.{ dir, "out-xcpp" });
    defer allocator.free(xcpp_out);
    const xcpp = try runRhc(allocator, &.{ "--make", main_path, "-XCPP", "-o", xcpp_out });
    defer xcpp.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, xcpp.term);
    try testing.expectEqualStrings("", xcpp.stdout);
    try expectContains(xcpp.stderr, "unsupported language extension '-XCPP'");
    try expectContains(xcpp.stderr, "CPP preprocessing is not supported");
    try expectContains(xcpp.stderr, "rhc does not run a C preprocessor");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "out-xcpp", .{}));

    const rsp_out = try std.fs.path.join(allocator, &.{ dir, "out-rsp" });
    defer allocator.free(rsp_out);
    var rsp_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer rsp_buf.deinit(allocator);
    try rsp_buf.print(allocator, "--make\n{s}\n-o\n{s}\n-cpp\n", .{ main_path, rsp_out });
    try tmp.dir.writeFile(io, .{ .sub_path = "cpp.rsp", .data = rsp_buf.items });
    const rsp_path = try std.fs.path.join(allocator, &.{ dir, "cpp.rsp" });
    defer allocator.free(rsp_path);
    const rsp_arg = try std.fmt.allocPrint(allocator, "@{s}", .{rsp_path});
    defer allocator.free(rsp_arg);
    const via_rsp = try runRhc(allocator, &.{rsp_arg});
    defer via_rsp.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, via_rsp.term);
    try testing.expectEqualStrings("", via_rsp.stdout);
    try expectContains(via_rsp.stderr, "-cpp");
    try expectContains(via_rsp.stderr, "CPP preprocessing is not supported");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "out-rsp", .{}));
}

test "cli e2e: ghc compat rejects foreign inputs with kind-specific diagnostics" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    const cases = [_]struct {
        name: []const u8,
        content: ?[]const u8,
        label: []const u8,
        reason: []const u8,
    }{
        .{ .name = "probe.c", .content = "int main(void) { return 0; }\n", .label = "C/C++ source", .reason = "rhc does not compile C/C++ code" },
        .{ .name = "probe.cpp", .content = "int main() { return 0; }\n", .label = "C/C++ source", .reason = "rhc does not compile C/C++ code" },
        .{ .name = "probe.o", .content = null, .label = "object file", .reason = "rhc does not link object files" },
        .{ .name = "probe.s", .content = ".globl main\n", .label = "assembly source", .reason = "rhc does not assemble" },
        .{ .name = "probe.S", .content = ".globl main\n", .label = "assembly source", .reason = "rhc does not assemble" },
        .{ .name = "libprobe.a", .content = null, .label = "archive/shared library", .reason = "rhc does not link archives or shared libraries" },
        .{ .name = "probe.cmm", .content = "", .label = "Cmm source", .reason = "rhc does not compile Cmm code" },
    };
    for (cases, 0..) |case, idx| {
        if (case.content) |content| {
            try tmp.dir.writeFile(io, .{ .sub_path = case.name, .data = content });
        }
        const input_path = try std.fs.path.join(allocator, &.{ dir, case.name });
        defer allocator.free(input_path);
        const out_name = try std.fmt.allocPrint(allocator, "out-{d}", .{idx});
        defer allocator.free(out_name);
        const out_path = try std.fs.path.join(allocator, &.{ dir, out_name });
        defer allocator.free(out_path);

        const result = try runRhc(allocator, &.{ "--make", input_path, "-o", out_path });
        defer result.deinit(allocator);
        try testing.expectEqual(process.Child.Term{ .exited = 1 }, result.term);
        try testing.expectEqualStrings("", result.stdout);
        try expectContains(result.stderr, case.label);
        try expectContains(result.stderr, input_path);
        try expectContains(result.stderr, "only Haskell source files (.hs) are supported");
        try expectContains(result.stderr, case.reason);
        try testing.expectError(error.FileNotFound, tmp.dir.access(io, out_name, .{}));
    }

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "module Main where\n\nmain :: IO ()\nmain = putStrLn \"mixed-never\"\n",
    });
    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);
    const mixed_c = try std.fs.path.join(allocator, &.{ dir, "probe.c" });
    defer allocator.free(mixed_c);
    const mixed_out = try std.fs.path.join(allocator, &.{ dir, "mixed-out" });
    defer allocator.free(mixed_out);
    const mixed = try runRhc(allocator, &.{ "--make", main_path, mixed_c, "-o", mixed_out });
    defer mixed.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, mixed.term);
    try testing.expectEqualStrings("", mixed.stdout);
    try expectContains(mixed.stderr, "C/C++ source input");
    try expectContains(mixed.stderr, "probe.c");
    try expectContains(mixed.stderr, "only Haskell source files (.hs) are supported");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "mixed-out", .{}));
}

test "cli e2e: ghc compat accepts inert -I and -optP flags on plain Haskell build" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.createDirPath(io, "include");
    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "module Main where\n\nmain :: IO ()\nmain = putStrLn \"inert-flags-ok\"\n",
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "ghc-options", .data = "-DIGNORED=1\n" });
    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);
    const include_dir = try std.fs.path.join(allocator, &.{ dir, "include" });
    defer allocator.free(include_dir);
    const ghc_options = try std.fs.path.join(allocator, &.{ dir, "ghc-options" });
    defer allocator.free(ghc_options);
    const bin_path = try std.fs.path.join(allocator, &.{ dir, "inert-flags-bin" });
    defer allocator.free(bin_path);
    const attached_include = try std.fmt.allocPrint(allocator, "-I{s}", .{include_dir});
    defer allocator.free(attached_include);
    const attached_opt_p = try std.fmt.allocPrint(allocator, "-optP{s}", .{ghc_options});
    defer allocator.free(attached_opt_p);

    const build = try runRhc(allocator, &.{
        "-package-env=-",
        "--make",
        "-I",
        include_dir,
        attached_include,
        "-optP",
        "-include",
        attached_opt_p,
        main_path,
        "-o",
        bin_path,
    });
    defer build.deinit(allocator);
    if (build.term.exited != 0) {
        std.debug.print("rhc inert-flag build failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ build.term, build.stdout, build.stderr });
        return error.TestUnexpectedResult;
    }
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, build.term);

    const run = try runProgram(allocator, bin_path);
    defer run.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings("inert-flags-ok\n", run.stdout);
}

test "cli e2e: ghc compat rejects LANGUAGE CPP pragma (#1036)" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "{-# LANGUAGE CPP #-}\nmodule Main where\n\nmain :: IO ()\nmain = putStrLn \"cpp-not-supported\"\n",
    });
    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);
    const out = try std.fs.path.join(allocator, &.{ dir, "cpp-exe" });
    defer allocator.free(out);

    const result = try runRhc(allocator, &.{ "--make", "-package-env=-", main_path, "-o", out });
    defer result.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, result.term);
    try expectContains(result.stderr, "Main.hs:1:14-17");
    try expectContains(result.stderr, "CPP preprocessing is not supported: rhc does not run a C preprocessor");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "cpp-exe", .{}));
}

test "cli e2e: ghc compat still builds with NoCPP pragma (#1036)" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "{-# LANGUAGE NoCPP #-}\nmodule Main where\n\nmain :: IO ()\nmain = putStrLn \"no-cpp-ok\"\n",
    });
    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);
    const out = try std.fs.path.join(allocator, &.{ dir, "nocpp-exe" });
    defer allocator.free(out);

    const result = try runRhc(allocator, &.{ "--make", "-package-env=-", main_path, "-o", out });
    defer result.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);

    const run = try runProgram(allocator, out);
    defer run.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings("no-cpp-ok\n", run.stdout);
}

test "cli e2e: ghc compat rejects unsupported codegen flags" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "module Main where\n\nmain :: IO ()\nmain = putStrLn \"never\"\n",
    });
    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);
    const out = try std.fs.path.join(allocator, &.{ dir, "never-built" });
    defer allocator.free(out);

    const result = try runRhc(allocator, &.{ "--make", "-fllvm", main_path, "-o", out });
    defer result.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, result.term);
    try expectContains(result.stderr, "unsupported codegen-changing flag");
    try expectContains(result.stderr, "-fllvm");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "never-built", .{}));

    const ext = try runRhc(allocator, &.{ "--make", "-XArrows", main_path });
    defer ext.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, ext.term);
    try expectContains(ext.stderr, "unsupported language extension");
    try expectContains(ext.stderr, "-XArrows");
    try expectContains(ext.stderr, "supported extensions are");
    try expectContains(ext.stderr, "-XHaskell2010");
    try expectContains(ext.stderr, "-XNoImplicitPrelude");
    try expectContains(ext.stderr, "-XTypeApplications");
}

test "cli e2e: ghc compat -XNoImplicitPrelude requires explicit Prelude import" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const allocator = arena_state.allocator();
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);

    // GHC: `ghc -XNoImplicitPrelude` suppresses the implicit Prelude, so
    // `putStrLn` is out of scope until the module imports Prelude itself.
    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data =
        \\module Main where
        \\
        \\main :: IO ()
        \\main = putStrLn "no-implicit-prelude"
        \\
        ,
    });
    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    const denied_bin = try std.fs.path.join(allocator, &.{ dir, "denied-bin" });

    const denied = try runRhc(allocator, &.{ "--make", "-XNoImplicitPrelude", main_path, "-o", denied_bin });
    defer denied.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, denied.term);
    try expectContains(denied.stderr, "putStrLn");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "denied-bin", .{}));

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data =
        \\module Main where
        \\
        \\import Prelude
        \\
        \\main :: IO ()
        \\main = putStrLn "no-implicit-prelude-ok"
        \\
        ,
    });
    const allowed_bin = try std.fs.path.join(allocator, &.{ dir, "allowed-bin" });
    const allowed = try runRhc(allocator, &.{ "--make", "-XNoImplicitPrelude", main_path, "-o", allowed_bin });
    defer allowed.deinit(allocator);
    if (allowed.term.exited != 0) {
        std.debug.print("rhc -XNoImplicitPrelude build failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ allowed.term, allowed.stdout, allowed.stderr });
        return error.TestUnexpectedResult;
    }

    const run = try runProgram(allocator, allowed_bin);
    defer run.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings("no-implicit-prelude-ok\n", run.stdout);
}

test "cli e2e: ghc compat -XTypeApplications and -XHaskell2010 edition ordering" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const allocator = arena_state.allocator();
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data =
        \\module Main where
        \\
        \\main :: IO ()
        \\main = putStrLn "type-applications-ok"
        \\
        ,
    });
    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });

    // GHC advertises TypeApplications in --supported-languages; passing
    // `-XTypeApplications` must be accepted for a pragma-less module.
    const type_apps_bin = try std.fs.path.join(allocator, &.{ dir, "type-apps-bin" });
    const type_apps = try runRhc(allocator, &.{ "--make", "-XTypeApplications", main_path, "-o", type_apps_bin });
    defer type_apps.deinit(allocator);
    if (type_apps.term.exited != 0) {
        std.debug.print("rhc -XTypeApplications build failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ type_apps.term, type_apps.stdout, type_apps.stderr });
        return error.TestUnexpectedResult;
    }
    const run_type_apps = try runProgram(allocator, type_apps_bin);
    defer run_type_apps.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run_type_apps.term);
    try testing.expectEqualStrings("type-applications-ok\n", run_type_apps.stdout);

    // GHC keeps explicit -X flags regardless of where -XHaskell2010 appears:
    // -XNoImplicitPrelude before or after the edition flag still excludes the
    // implicit Prelude, so pragma-less putStrLn is rejected.
    const edition_first_bin = try std.fs.path.join(allocator, &.{ dir, "edition-first-bin" });
    const edition_first = try runRhc(allocator, &.{
        "--make",
        "-XHaskell2010",
        "-XNoImplicitPrelude",
        "-XHaskell2010",
        main_path,
        "-o",
        edition_first_bin,
    });
    defer edition_first.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, edition_first.term);
    try expectContains(edition_first.stderr, "putStrLn");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "edition-first-bin", .{}));

    const edition_last_bin = try std.fs.path.join(allocator, &.{ dir, "edition-last-bin" });
    const edition_last = try runRhc(allocator, &.{
        "--make",
        "-XNoImplicitPrelude",
        "-XHaskell2010",
        main_path,
        "-o",
        edition_last_bin,
    });
    defer edition_last.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, edition_last.term);
    try expectContains(edition_last.stderr, "putStrLn");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "edition-last-bin", .{}));
}

test "cli e2e: ghc compat enforces package visibility with -hide-all-packages" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "module Main where\n\nmain :: IO ()\nmain = putStrLn \"visible-ok\"\n",
    });
    try tmp.dir.writeFile(io, .{
        .sub_path = "HiddenDep.hs",
        .data = "module MainHidden where\n\nimport GHC.Base\n\nanswer :: Char\nanswer = 'x'\n",
    });
    try tmp.dir.createDirPath(io, "pkgdb");

    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);
    const hidden_path = try std.fs.path.join(allocator, &.{ dir, "HiddenDep.hs" });
    defer allocator.free(hidden_path);
    const pkgdb = try std.fs.path.join(allocator, &.{ dir, "pkgdb" });
    defer allocator.free(pkgdb);
    const hidden_exe = try std.fs.path.join(allocator, &.{ dir, "hidden-exe" });
    defer allocator.free(hidden_exe);
    const dep_exe = try std.fs.path.join(allocator, &.{ dir, "dep-exe" });
    defer allocator.free(dep_exe);
    const visible_exe = try std.fs.path.join(allocator, &.{ dir, "visible-exe" });
    defer allocator.free(visible_exe);

    // -hide-all-packages with no exposed package hides the implicit Prelude.
    const hidden = try runRhc(allocator, &.{
        "--make",
        "-package-env=-",
        "-hide-all-packages",
        "-O0",
        main_path,
        "-o",
        hidden_exe,
    });
    defer hidden.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, hidden.term);
    try expectContains(hidden.stderr, "E019");
    try expectContains(hidden.stderr, "Prelude");
    try expectContains(hidden.stderr, "base");
    try expectContains(hidden.stderr, "-package base");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "hidden-exe", .{}));

    // base is exposed, but its hidden dependency rhc-internal (GHC.Base) is not.
    const dep = try runRhc(allocator, &.{
        "--make",
        "-package-env=-",
        "-hide-all-packages",
        "-package",
        "base",
        "-O0",
        hidden_path,
        "-o",
        dep_exe,
    });
    defer dep.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, dep.term);
    try expectContains(dep.stderr, "E019");
    try expectContains(dep.stderr, "GHC.Base");
    try expectContains(dep.stderr, "rhc-internal");
    try expectContains(dep.stderr, "-package rhc-internal");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "dep-exe", .{}));

    // Explicitly exposing base, plus -no-user-package-db with an explicit
    // package DB, builds and runs.
    const visible = try runRhc(allocator, &.{
        "--make",
        "-package-env=-",
        "-hide-all-packages",
        "-package",
        "base",
        "-this-unit-id",
        "main-1.0",
        "-no-user-package-db",
        "-package-db",
        pkgdb,
        "-O0",
        main_path,
        "-o",
        visible_exe,
    });
    defer visible.deinit(allocator);
    if (visible.term.exited != 0) {
        std.debug.print("rhc package visibility build failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ visible.term, visible.stdout, visible.stderr });
        return error.TestUnexpectedResult;
    }
    const run = try runProgram(allocator, visible_exe);
    defer run.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings("visible-ok\n", run.stdout);
}

test "cli e2e: ghc compat package selection and unit-id diagnostics" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "module Main where\n\nmain :: IO ()\nmain = putStrLn \"never\"\n",
    });
    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);
    const out = try std.fs.path.join(allocator, &.{ dir, "never-exe" });
    defer allocator.free(out);

    const missing_pkg = try runRhc(allocator, &.{
        "--make",
        "-package-env=-",
        "-hide-all-packages",
        "-package",
        "no-such-pkg",
        "-O0",
        main_path,
        "-o",
        out,
    });
    defer missing_pkg.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, missing_pkg.term);
    try expectContains(missing_pkg.stderr, "E018");
    try expectContains(missing_pkg.stderr, "no-such-pkg");
    try expectContains(missing_pkg.stderr, "-package");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "never-exe", .{}));

    const missing_id = try runRhc(allocator, &.{
        "--make",
        "-package-env=-",
        "-hide-all-packages",
        "-package-id",
        "no-such-1.0",
        "-O0",
        main_path,
        "-o",
        out,
    });
    defer missing_id.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, missing_id.term);
    try expectContains(missing_id.stderr, "E018");
    try expectContains(missing_id.stderr, "no-such-1.0");
    try expectContains(missing_id.stderr, "-package-id");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "never-exe", .{}));

    const collision = try runRhc(allocator, &.{
        "--make",
        "-package-env=-",
        "-hide-all-packages",
        "-package",
        "base",
        "-this-unit-id",
        "base-0.1.0",
        "-O0",
        main_path,
        "-o",
        out,
    });
    defer collision.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, collision.term);
    try expectContains(collision.stderr, "E021");
    try expectContains(collision.stderr, "base-0.1.0");
    try expectContains(collision.stderr, "base");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "never-exe", .{}));

    const malformed = try runRhc(allocator, &.{
        "--make",
        "-package-env=-",
        "-hide-all-packages",
        "-package",
        "base",
        "-this-unit-id",
        "bad id",
        "-O0",
        main_path,
        "-o",
        out,
    });
    defer malformed.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, malformed.term);
    try expectContains(malformed.stderr, "E020");
    try expectContains(malformed.stderr, "bad id");
    try expectContains(malformed.stderr, "-this-unit-id");
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "never-exe", .{}));
}

test "cli e2e: ghc compat -c honors distinct output directories and excludes boot artifacts" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.writeFile(io, .{
        .sub_path = "Helper.hs",
        .data = "module Helper where\n\ngreeting = \"distinct-dirs-ok\"\n",
    });
    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "module Main where\n\nimport Helper\n\nmain :: IO ()\nmain = putStrLn greeting\n",
    });

    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);
    const helper_path = try std.fs.path.join(allocator, &.{ dir, "Helper.hs" });
    defer allocator.free(helper_path);
    const out_dir = try std.fs.path.join(allocator, &.{ dir, "out" });
    defer allocator.free(out_dir);
    const obj_dir = try std.fs.path.join(allocator, &.{ dir, "obj" });
    defer allocator.free(obj_dir);
    const hi_dir = try std.fs.path.join(allocator, &.{ dir, "hi" });
    defer allocator.free(hi_dir);
    const hie_dir = try std.fs.path.join(allocator, &.{ dir, "hie" });
    defer allocator.free(hie_dir);
    const stub_dir = try std.fs.path.join(allocator, &.{ dir, "stub" });
    defer allocator.free(stub_dir);

    var env = try sanitizedPackageEnv(allocator);
    defer env.deinit();

    const result = try runRhcWithEnvInDir(allocator, &.{
        "-package-env=-",
        "-c",
        "-outputdir",
        out_dir,
        "-odir",
        obj_dir,
        "-hidir",
        hi_dir,
        "-hiedir",
        hie_dir,
        "-stubdir",
        stub_dir,
        "-O0",
        main_path,
        helper_path,
    }, &env, dir);
    defer result.deinit(allocator);
    if (result.term.exited != 0) {
        std.debug.print("rhc -c distinct dirs failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ result.term, result.stdout, result.stderr });
        return error.TestUnexpectedResult;
    }

    try expectDirectoryFilesExact(&tmp, "obj", &.{ "Main.bc", "Helper.bc" });
    try expectDirectoryFilesExact(&tmp, "hi", &.{ "Main.rhi", "Helper.rhi" });
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "out", .{}));
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "hie", .{}));
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "stub", .{}));
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "Main", .{}));
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "Main.bc", .{}));
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "Main.rhi", .{}));
}

test "cli e2e: ghc compat -c -outputdir fallback excludes boot artifacts" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "module Main where\n\nmain :: IO ()\nmain = putStrLn \"outputdir-fallback-ok\"\n",
    });

    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);
    const out_dir = try std.fs.path.join(allocator, &.{ dir, "out" });
    defer allocator.free(out_dir);

    var env = try sanitizedPackageEnv(allocator);
    defer env.deinit();

    const result = try runRhcWithEnvInDir(allocator, &.{
        "-package-env=-",
        "-c",
        "-outputdir",
        out_dir,
        "-O0",
        main_path,
    }, &env, dir);
    defer result.deinit(allocator);
    if (result.term.exited != 0) {
        std.debug.print("rhc -c outputdir fallback failed ({any})\nstdout: {s}\nstderr: {s}\n", .{ result.term, result.stdout, result.stderr });
        return error.TestUnexpectedResult;
    }

    try expectDirectoryFilesExact(&tmp, "out", &.{ "Main.bc", "Main.rhi" });
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "Main", .{}));
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "Main.bc", .{}));
    try testing.expectError(error.FileNotFound, tmp.dir.access(io, "Main.rhi", .{}));
}

test "cli e2e: ghc compat build --emit-boot-artifacts requires --artifact-dir" {
    const allocator = testing.allocator;
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmpDirPath(allocator, &tmp);
    defer allocator.free(dir);

    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "module Main where\n\nmain :: IO ()\nmain = putStrLn \"never\"\n",
    });
    const main_path = try std.fs.path.join(allocator, &.{ dir, "Main.hs" });
    defer allocator.free(main_path);

    const result = try runRhc(allocator, &.{ "build", "--no-link", "--emit-boot-artifacts", main_path });
    defer result.deinit(allocator);
    try testing.expectEqual(process.Child.Term{ .exited = 1 }, result.term);
    try testing.expectEqual(@as(usize, 0), result.stdout.len);
    try expectContains(result.stderr, "rhc build: --emit-boot-artifacts requires --artifact-dir");
}
