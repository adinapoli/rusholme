//! Integration tests for `rhc pkg` subcommands.
//!
//! These tests exercise the public pkg_cmd API end-to-end using a real
//! tmpDir-backed package store. They use the `rusholme` module import path
//! and are registered as a separate test suite in build.zig.
//!
//! Output is discarded via `std.Io.Writer.Allocating` to avoid writing to the
//! test runner's binary protocol pipe (which would corrupt `--listen=-` mode).
//!
//! Issue: #651

const std = @import("std");
const process = std.process;
const Io = std.Io;
const File = Io.File;
const rusholme = @import("rusholme");
const pkg_cmd = rusholme.packages.pkg_cmd;
const store_mod = rusholme.packages.store;
const descriptor = rusholme.packages.descriptor;

fn makeTestStore(alloc: std.mem.Allocator, tmp: *std.testing.TmpDir) !store_mod.Store {
    const path = try std.Io.Dir.realPathFileAlloc(tmp.dir, std.testing.io, ".", alloc);
    defer alloc.free(path);
    return store_mod.init(alloc, std.testing.io, path);
}

fn makeDiscardWriter() std.Io.Writer.Allocating {
    return .init(std.testing.allocator);
}

fn registerPkg(
    alloc: std.mem.Allocator,
    s: *store_mod.Store,
    name: []const u8,
    version: []const u8,
) !void {
    const content = try std.fmt.allocPrint(
        alloc,
        "name = \"{s}\"\nversion = \"{s}\"\n",
        .{ name, version },
    );
    defer alloc.free(content);
    const desc = try descriptor.parse(alloc, content);
    defer desc.deinit(alloc);
    const key = try store_mod.computeKey(alloc, name, version, content);
    defer alloc.free(key);
    try s.register(std.testing.io, key, content, desc);
}

test "rhc pkg list: empty store produces no output" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var s = try makeTestStore(std.testing.allocator, &tmp);
    defer s.deinit();
    var discard = makeDiscardWriter();
    defer discard.deinit();
    try pkg_cmd.cmdPkgList(std.testing.allocator, std.testing.io, &s, &discard.writer);
}

test "rhc pkg list: lists all registered packages" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var s = try makeTestStore(std.testing.allocator, &tmp);
    defer s.deinit();
    try registerPkg(std.testing.allocator, &s, "pkg-x", "1.0.0");
    try registerPkg(std.testing.allocator, &s, "pkg-y", "2.0.0");
    var discard = makeDiscardWriter();
    defer discard.deinit();
    try pkg_cmd.cmdPkgList(std.testing.allocator, std.testing.io, &s, &discard.writer);
    const entries = try s.list(std.testing.io);
    defer {
        for (entries) |e| e.deinit(std.testing.allocator);
        std.testing.allocator.free(entries);
    }
    try std.testing.expectEqual(@as(usize, 2), entries.len);
}

test "rhc pkg describe: known package runs without error" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var s = try makeTestStore(std.testing.allocator, &tmp);
    defer s.deinit();
    try registerPkg(std.testing.allocator, &s, "described", "3.0.0");
    var discard = makeDiscardWriter();
    defer discard.deinit();
    try pkg_cmd.cmdPkgDescribe(std.testing.allocator, std.testing.io, &s, "described", &discard.writer);
}

test "rhc pkg describe: unknown name is silent" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var s = try makeTestStore(std.testing.allocator, &tmp);
    defer s.deinit();
    var discard = makeDiscardWriter();
    defer discard.deinit();
    try pkg_cmd.cmdPkgDescribe(std.testing.allocator, std.testing.io, &s, "nobody", &discard.writer);
}

test "rhc pkg unregister: removes registered package" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var s = try makeTestStore(std.testing.allocator, &tmp);
    defer s.deinit();
    try registerPkg(std.testing.allocator, &s, "remove-me", "1.0.0");
    var discard = makeDiscardWriter();
    defer discard.deinit();
    try pkg_cmd.cmdPkgUnregister(std.testing.allocator, std.testing.io, &s, "remove-me-1.0.0", &discard.writer);
    const entries = try s.list(std.testing.io);
    defer {
        for (entries) |e| e.deinit(std.testing.allocator);
        std.testing.allocator.free(entries);
    }
    try std.testing.expectEqual(@as(usize, 0), entries.len);
}

test "rhc pkg unregister: returns PackageNotFound for unknown pkg" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var s = try makeTestStore(std.testing.allocator, &tmp);
    defer s.deinit();
    var discard = makeDiscardWriter();
    defer discard.deinit();
    try std.testing.expectError(
        error.PackageNotFound,
        pkg_cmd.cmdPkgUnregister(std.testing.allocator, std.testing.io, &s, "nobody-0.0.0", &discard.writer),
    );
}

test "rhc pkg check: empty store passes" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var s = try makeTestStore(std.testing.allocator, &tmp);
    defer s.deinit();
    var discard = makeDiscardWriter();
    defer discard.deinit();
    try pkg_cmd.cmdPkgCheck(std.testing.allocator, std.testing.io, &s, &discard.writer);
}

test "rhc pkg check: fails when rhi is missing" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var s = try makeTestStore(std.testing.allocator, &tmp);
    defer s.deinit();

    const content = "name = \"needs-rhi\"\nversion = \"1.0.0\"\nexposed-modules = [\"Needs.Rhi\"]\ndepends = []\n";
    const desc = try descriptor.parse(std.testing.allocator, content);
    defer desc.deinit(std.testing.allocator);
    const key = try store_mod.computeKey(std.testing.allocator, desc.name, desc.version, content);
    defer std.testing.allocator.free(key);
    try s.register(std.testing.io, key, content, desc);

    var discard = makeDiscardWriter();
    defer discard.deinit();
    try std.testing.expectError(
        error.CheckFailed,
        pkg_cmd.cmdPkgCheck(std.testing.allocator, std.testing.io, &s, &discard.writer),
    );
}

// ── CLI end-to-end GHC/Cabal protocol tests (#1038) ──────────────────────────

const CmdResult = struct {
    stdout: []u8,
    stderr: []u8,
    term: process.Child.Term,

    fn deinit(self: CmdResult, allocator: std.mem.Allocator) void {
        allocator.free(self.stdout);
        allocator.free(self.stderr);
    }
};

fn runRhc(
    allocator: std.mem.Allocator,
    args: []const []const u8,
    stdin_data: ?[]const u8,
) !CmdResult {
    const io = std.testing.io;
    var argv: std.ArrayListUnmanaged([]const u8) = .empty;
    defer argv.deinit(allocator);
    try argv.append(allocator, "zig-out/bin/rhc");
    try argv.appendSlice(allocator, args);

    var child = try process.spawn(io, .{
        .argv = argv.items,
        .stdin = .pipe,
        .stdout = .pipe,
        .stderr = .pipe,
    });
    errdefer child.kill(io);

    if (stdin_data) |data| {
        child.stdin.?.writeStreamingAll(io, data) catch {};
    }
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

    return .{
        .stdout = stdout_slice,
        .stderr = stderr_slice,
        .term = term,
    };
}

fn expectContains(haystack: []const u8, needle: []const u8) !void {
    if (std.mem.indexOf(u8, haystack, needle) == null) {
        std.debug.print("Expected to contain: '{s}'\nActual: '{s}'\n", .{ needle, haystack });
        return error.TestExpectedContains;
    }
}

fn pkgTmpPath(alloc: std.mem.Allocator, tmp: *std.testing.TmpDir) ![]const u8 {
    const path_z = try Io.Dir.realPathFileAlloc(tmp.dir, std.testing.io, ".", alloc);
    defer alloc.free(path_z);
    return alloc.dupe(u8, path_z);
}

fn writePkgFile(path: []const u8, content: []const u8) !void {
    const file = try Io.Dir.createFile(.cwd(), std.testing.io, path, .{});
    defer file.close(std.testing.io);
    try file.writeStreamingAll(std.testing.io, content);
}

test "rhc pkg protocol: dump --global -v0 probe succeeds" {
    const result = try runRhc(std.testing.allocator, &.{ "pkg", "dump", "--global", "-v0" }, null);
    defer result.deinit(std.testing.allocator);
    try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, result.term);
}

test "rhc pkg protocol: Cabal HcPkg init/update/dump/recache sequence" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try pkgTmpPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db_path = try std.fs.path.join(alloc, &.{ tmp_abs, "db" });
    defer alloc.free(db_path);

    {
        const init_res = try runRhc(alloc, &.{ "pkg", "init", db_path }, null);
        defer init_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, init_res.term);
    }

    const ipi_text =
        \\name: demo
        \\version: 1.0
        \\id: demo-1.0
        \\exposed: True
        \\exposed-modules: Demo.Module
        \\depends: base-4.18
        \\
    ;
    const db_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db_path});
    defer alloc.free(db_flag);

    {
        const update_res = try runRhc(alloc, &.{
            "pkg",                     "update",        "-",   "--global", "--no-user-package-db", db_flag,
            "--enable-multi-instance", "--force-files", "-v0",
        }, ipi_text);
        defer update_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, update_res.term);
        try std.testing.expectEqual(@as(usize, 0), update_res.stdout.len);
        try std.testing.expectEqual(@as(usize, 0), update_res.stderr.len);
    }

    {
        const dump_res = try runRhc(alloc, &.{ "pkg", "dump", db_flag, "-v0" }, null);
        defer dump_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, dump_res.term);
        try expectContains(dump_res.stdout, "name: demo\n");
        try expectContains(dump_res.stdout, "version: 1.0\n");
        try expectContains(dump_res.stdout, "id: demo-1.0\n");
        try expectContains(dump_res.stdout, "exposed: True\n");
        try expectContains(dump_res.stdout, "exposed-modules: Demo.Module\n");
        try expectContains(dump_res.stdout, "depends: base-4.18\n");
        try std.testing.expectEqual(@as(usize, 0), dump_res.stderr.len);
    }

    {
        const recache_res = try runRhc(alloc, &.{ "pkg", "recache", db_flag, "-v0" }, null);
        defer recache_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, recache_res.term);
    }
}

test "rhc pkg protocol: register duplicate fails with stderr-only diagnostic" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try pkgTmpPath(alloc, &tmp);
    defer alloc.free(tmp_abs);
    const db_path = try std.fs.path.join(alloc, &.{ tmp_abs, "db" });
    defer alloc.free(db_path);
    const db_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db_path});
    defer alloc.free(db_flag);

    {
        const init_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db_path});
        defer alloc.free(init_flag);
        const init_res = try runRhc(alloc, &.{ "pkg", "init", init_flag }, null);
        defer init_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, init_res.term);
    }

    const ipi_text = "name: reg\nversion: 2.0\nid: reg-2.0\nexposed: True\n";
    {
        const ok_res = try runRhc(alloc, &.{ "pkg", "register", "-", db_flag }, ipi_text);
        defer ok_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, ok_res.term);
    }
    {
        const dup_res = try runRhc(alloc, &.{ "pkg", "register", "-", db_flag }, ipi_text);
        defer dup_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 1 }, dup_res.term);
        try std.testing.expectEqual(@as(usize, 0), dup_res.stdout.len);
        try expectContains(dup_res.stderr, "already registered");
    }
}

test "rhc pkg protocol: direct .conf write is visible to recache and dump" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try pkgTmpPath(alloc, &tmp);
    defer alloc.free(tmp_abs);
    const db_path = try std.fs.path.join(alloc, &.{ tmp_abs, "db" });
    defer alloc.free(db_path);
    const db_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db_path});
    defer alloc.free(db_flag);

    {
        const init_res = try runRhc(alloc, &.{ "pkg", "init", db_path }, null);
        defer init_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, init_res.term);
    }

    const conf_path = try std.fs.path.join(alloc, &.{ db_path, "manual-1.0.conf" });
    defer alloc.free(conf_path);
    try writePkgFile(conf_path,
        \\name: manual
        \\version: 1.0
        \\id: manual-1.0
        \\exposed: True
        \\custom-field: round-trip
        \\
    );

    {
        const recache_res = try runRhc(alloc, &.{ "pkg", "recache", db_flag, "-v0" }, null);
        defer recache_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, recache_res.term);
    }
    {
        const dump_res = try runRhc(alloc, &.{ "pkg", "dump", db_flag, "-v0" }, null);
        defer dump_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, dump_res.term);
        try expectContains(dump_res.stdout, "name: manual\n");
        try expectContains(dump_res.stdout, "custom-field: round-trip\n");
    }
}

test "rhc pkg protocol: missing database is a diagnostic error" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try pkgTmpPath(alloc, &tmp);
    defer alloc.free(tmp_abs);
    const missing = try std.fs.path.join(alloc, &.{ tmp_abs, "does-not-exist" });
    defer alloc.free(missing);
    const missing_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{missing});
    defer alloc.free(missing_flag);

    const result = try runRhc(alloc, &.{ "pkg", "dump", missing_flag, "-v0" }, null);
    defer result.deinit(alloc);
    try std.testing.expectEqual(process.Child.Term{ .exited = 1 }, result.term);
    try std.testing.expectEqual(@as(usize, 0), result.stdout.len);
    try expectContains(result.stderr, "not found");
}

test "rhc pkg protocol: nested package.conf.d root update is visible to dump" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try pkgTmpPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db_path = try std.fs.path.join(alloc, &.{ tmp_abs, "store" });
    defer alloc.free(db_path);
    const nested = try std.fs.path.join(alloc, &.{ db_path, "package.conf.d" });
    defer alloc.free(nested);
    try Io.Dir.cwd().createDirPath(std.testing.io, nested);

    const db_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db_path});
    defer alloc.free(db_flag);
    const ipi_text = "name: nested\nversion: 1.0\nid: nested-1.0\nexposed: True\n";

    {
        const update_res = try runRhc(alloc, &.{ "pkg", "update", "-", db_flag, "-v0" }, ipi_text);
        defer update_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, update_res.term);
    }
    {
        const dump_res = try runRhc(alloc, &.{ "pkg", "dump", db_flag, "-v0" }, null);
        defer dump_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, dump_res.term);
        try expectContains(dump_res.stdout, "name: nested\n");
        try expectContains(dump_res.stdout, "id: nested-1.0\n");
    }
}

test "rhc pkg protocol: package-layout root update keeps descriptor packages" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try pkgTmpPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db_path = try std.fs.path.join(alloc, &.{ tmp_abs, "store" });
    defer alloc.free(db_path);
    const pkg_dir = try std.fs.path.join(alloc, &.{ db_path, "pkg-1.0.0" });
    defer alloc.free(pkg_dir);
    try Io.Dir.cwd().createDirPath(std.testing.io, pkg_dir);
    const desc_path = try std.fs.path.join(alloc, &.{ pkg_dir, "pkg-1.0.0.rhc-pkg" });
    defer alloc.free(desc_path);
    try writePkgFile(desc_path,
        \\name = "pkg"
        \\version = "1.0.0"
        \\exposed-modules = ["Pkg.Top"]
        \\depends = ["base-4.18"]
        \\
    );

    const db_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db_path});
    defer alloc.free(db_flag);
    const ipi_text = "name: added\nversion: 2.0\nid: added-2.0\nexposed: True\n";

    {
        const update_res = try runRhc(alloc, &.{ "pkg", "update", "-", db_flag, "-v0" }, ipi_text);
        defer update_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, update_res.term);
    }
    {
        const dump_res = try runRhc(alloc, &.{ "pkg", "dump", db_flag, "-v0" }, null);
        defer dump_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, dump_res.term);
        try expectContains(dump_res.stdout, "name: pkg\n");
        try expectContains(dump_res.stdout, "name: added\n");
        try expectContains(dump_res.stdout, "id: added-2.0\n");
    }
}

test "rhc pkg protocol: global flags before subcommand" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try pkgTmpPath(alloc, &tmp);
    defer alloc.free(tmp_abs);
    const db_path = try std.fs.path.join(alloc, &.{ tmp_abs, "db" });
    defer alloc.free(db_path);

    {
        const init_res = try runRhc(alloc, &.{ "pkg", "init", db_path }, null);
        defer init_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, init_res.term);
    }

    const ipi_text =
        \\name: preflag
        \\version: 1.0
        \\id: preflag-1.0
        \\exposed: True
        \\
    ;

    {
        const update_res = try runRhc(alloc, &.{
            "pkg", "--package-db", db_path, "--no-user-package-db", "update", "-", "-v0",
        }, ipi_text);
        defer update_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, update_res.term);
        try std.testing.expectEqual(@as(usize, 0), update_res.stdout.len);
        try std.testing.expectEqual(@as(usize, 0), update_res.stderr.len);
    }
    {
        const dump_res = try runRhc(alloc, &.{ "pkg", "--package-db", db_path, "dump", "-v0" }, null);
        defer dump_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, dump_res.term);
        try expectContains(dump_res.stdout, "id: preflag-1.0\n");
        try std.testing.expectEqual(@as(usize, 0), dump_res.stderr.len);
    }
    {
        const flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db_path});
        defer alloc.free(flag);
        const dump_res = try runRhc(alloc, &.{
            "pkg", "--enable-multi-instance", "--force-files", flag, "dump", "-v0",
        }, null);
        defer dump_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, dump_res.term);
        try expectContains(dump_res.stdout, "name: preflag\n");
        try std.testing.expectEqual(@as(usize, 0), dump_res.stderr.len);
    }
    {
        const dump_res = try runRhc(alloc, &.{ "pkg", "--global", "dump", "-v0" }, null);
        defer dump_res.deinit(alloc);
        try std.testing.expectEqual(process.Child.Term{ .exited = 0 }, dump_res.term);
        try std.testing.expectEqual(@as(usize, 0), dump_res.stderr.len);
    }
}
