//! Boot-store layout integration tests (#837).
//!
//! These tests inspect the `zig-out/lib/rhc-store` tree produced by the
//! stage-2 bootstrap step and the build-script-generated package descriptors:
//! the three boot packages must live under `<pkg>-<version>/`, expose valid
//! `.rhc-pkg` descriptors, and have `.rhi`/`.bc` artifacts for every exposed
//! module — not flat at the store root.

const std = @import("std");
const rusholme = @import("rusholme");
const boot_packages = rusholme.packages.boot_packages;
const descriptor = rusholme.packages.descriptor;

const store_dir = "zig-out/lib/rhc-store";

fn moduleArtifactStem(
    alloc: std.mem.Allocator,
    pkg_dir: []const u8,
    module_name: []const u8,
) ![]u8 {
    const rel = try alloc.dupe(u8, module_name);
    defer alloc.free(rel);
    for (rel) |*c| {
        if (c.* == '.') c.* = std.fs.path.sep;
    }
    return std.fs.path.join(alloc, &.{ pkg_dir, rel });
}

test "boot store: three package directories exist" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = std.testing.io;

    var root = std.Io.Dir.cwd().openDir(io, store_dir, .{ .iterate = true }) catch |err| {
        std.debug.print("cannot open boot store '{s}': {}\n", .{ store_dir, err });
        return err;
    };
    defer root.close(io);

    for (boot_packages.packages) |pkg| {
        const dir_name = try pkg.dirName(alloc);
        const pkg_dir = try std.fs.path.join(alloc, &.{ store_dir, dir_name });
        var dir = std.Io.Dir.cwd().openDir(io, pkg_dir, .{}) catch |err| {
            std.debug.print("missing boot package directory '{s}': {}\n", .{ pkg_dir, err });
            return err;
        };
        dir.close(io);
    }
}

test "boot store: descriptors parse and match the manifest" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = std.testing.io;

    for (boot_packages.packages) |pkg| {
        const dir_name = try pkg.dirName(alloc);
        const desc_name = try std.fmt.allocPrint(alloc, "{s}.rhc-pkg", .{dir_name});
        const desc_path = try std.fs.path.join(alloc, &.{ store_dir, dir_name, desc_name });
        const content = std.Io.Dir.readFileAlloc(
            .cwd(),
            io,
            desc_path,
            alloc,
            .limited(1024 * 1024),
        ) catch |err| {
            std.debug.print("cannot read descriptor '{s}': {}\n", .{ desc_path, err });
            return err;
        };

        const desc = try descriptor.parse(alloc, content);
        try std.testing.expectEqualStrings(pkg.name, desc.name);
        try std.testing.expectEqualStrings(pkg.version, desc.version);

        try std.testing.expectEqual(pkg.exposed_modules.len, desc.exposed_modules.len);
        for (pkg.exposed_modules, desc.exposed_modules) |expected, actual| {
            try std.testing.expectEqualStrings(expected, actual);
        }

        try std.testing.expectEqual(pkg.depends.len, desc.depends.len);
        for (pkg.depends, desc.depends) |expected, actual| {
            try std.testing.expectEqualStrings(expected, actual);
        }
    }
}

test "boot store: exposed modules have .rhi and .bc under package dirs" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = std.testing.io;

    for (boot_packages.packages) |pkg| {
        const dir_name = try pkg.dirName(alloc);
        const pkg_dir = try std.fs.path.join(alloc, &.{ store_dir, dir_name });
        for (pkg.exposed_modules) |module_name| {
            const stem = try moduleArtifactStem(alloc, pkg_dir, module_name);
            const rhi_path = try std.fmt.allocPrint(alloc, "{s}.rhi", .{stem});
            const bc_path = try std.fmt.allocPrint(alloc, "{s}.bc", .{stem});

            const rhi_data = std.Io.Dir.readFileAlloc(.cwd(), io, rhi_path, alloc, .limited(16 * 1024 * 1024)) catch |err| {
                std.debug.print("missing boot artifact '{s}': {}\n", .{ rhi_path, err });
                return err;
            };
            try std.testing.expect(rhi_data.len > 0);

            const bc_data = std.Io.Dir.readFileAlloc(.cwd(), io, bc_path, alloc, .limited(16 * 1024 * 1024)) catch |err| {
                std.debug.print("missing boot artifact '{s}': {}\n", .{ bc_path, err });
                return err;
            };
            try std.testing.expect(bc_data.len > 0);
        }
    }
}

test "boot store: absolute-path shadow Prelude routes artifacts flat and preserves boot package" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = std.testing.io;

    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_root = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    const shadow_path = try std.fs.path.join(alloc, &.{ tmp_root, "Prelude.hs" });
    try tmp.dir.writeFile(io, .{
        .sub_path = "Prelude.hs",
        .data = "{-# LANGUAGE NoImplicitPrelude #-}\nmodule Prelude (shadowAnswer) where\nshadowAnswer :: Char\nshadowAnswer = 'x'\n",
    });

    const store_path = try std.fs.path.join(alloc, &.{ tmp_root, "store" });
    try tmp.dir.createDirPath(io, "store/base-0.1.0");
    const boot_rhi = try std.fs.path.join(alloc, &.{ store_path, "base-0.1.0", "Prelude.rhi" });
    const boot_bc = try std.fs.path.join(alloc, &.{ store_path, "base-0.1.0", "Prelude.bc" });
    try tmp.dir.writeFile(io, .{ .sub_path = "store/base-0.1.0/Prelude.rhi", .data = "boot-rhi-marker" });
    try tmp.dir.writeFile(io, .{ .sub_path = "store/base-0.1.0/Prelude.bc", .data = "boot-bc-marker" });

    const argv = [_][]const u8{
        "zig-out/bin/rhc",
        "build",
        "--no-link",
        "--artifact-dir",
        store_path,
        shadow_path,
    };
    const result = try std.process.run(alloc, io, .{ .argv = &argv });
    switch (result.term) {
        .exited => |code| if (code != 0) {
            std.debug.print("shadow build failed (exit {d}): {s}\n", .{ code, result.stderr });
            return error.TestUnexpectedResult;
        },
        else => {
            std.debug.print("shadow build terminated abnormally: {any}\n", .{result.term});
            return error.TestUnexpectedResult;
        },
    }

    // Boot package artifacts must not be overwritten by the user shadow.
    const boot_rhi_after = try std.Io.Dir.readFileAlloc(.cwd(), io, boot_rhi, alloc, .limited(1024));
    try std.testing.expectEqualStrings("boot-rhi-marker", boot_rhi_after);
    const boot_bc_after = try std.Io.Dir.readFileAlloc(.cwd(), io, boot_bc, alloc, .limited(1024));
    try std.testing.expectEqualStrings("boot-bc-marker", boot_bc_after);

    // The shadowing user module is user code: its artifacts stay flat.
    const flat_rhi = try std.fs.path.join(alloc, &.{ store_path, "Prelude.rhi" });
    const flat_bc = try std.fs.path.join(alloc, &.{ store_path, "Prelude.bc" });
    const rhi_data = try std.Io.Dir.readFileAlloc(.cwd(), io, flat_rhi, alloc, .limited(16 * 1024 * 1024));
    try std.testing.expect(rhi_data.len > 0);
    const bc_data = try std.Io.Dir.readFileAlloc(.cwd(), io, flat_bc, alloc, .limited(16 * 1024 * 1024));
    try std.testing.expect(bc_data.len > 0);
}

test "boot store: user rhc build --artifact-dir excludes boot package artifacts" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = std.testing.io;

    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_root = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    try tmp.dir.writeFile(io, .{
        .sub_path = "Main.hs",
        .data = "module Main where\n\nmain :: IO ()\nmain = putStrLn \"user-only\"\n",
    });
    const main_path = try std.fs.path.join(alloc, &.{ tmp_root, "Main.hs" });
    const store_path = try std.fs.path.join(alloc, &.{ tmp_root, "store" });

    const argv = [_][]const u8{
        "zig-out/bin/rhc",
        "build",
        "--no-link",
        "--artifact-dir",
        store_path,
        main_path,
    };
    const result = try std.process.run(alloc, io, .{ .argv = &argv });
    switch (result.term) {
        .exited => |code| if (code != 0) {
            std.debug.print("user artifact build failed (exit {d}): {s}\n", .{ code, result.stderr });
            return error.TestUnexpectedResult;
        },
        else => {
            std.debug.print("user artifact build terminated abnormally: {any}\n", .{result.term});
            return error.TestUnexpectedResult;
        },
    }

    for ([_][]const u8{ "Main.rhi", "Main.bc" }) |artifact_name| {
        const artifact_path = try std.fs.path.join(alloc, &.{ store_path, artifact_name });
        const data = try std.Io.Dir.readFileAlloc(.cwd(), io, artifact_path, alloc, .limited(16 * 1024 * 1024));
        try std.testing.expect(data.len > 0);
    }

    for (boot_packages.packages) |pkg| {
        const dir_name = try pkg.dirName(alloc);
        const pkg_dir = try std.fs.path.join(alloc, &.{ store_path, dir_name });
        try std.testing.expectError(error.FileNotFound, std.Io.Dir.access(.cwd(), io, pkg_dir, .{}));
        for (pkg.exposed_modules) |module_name| {
            const flat_stem = try moduleArtifactStem(alloc, store_path, module_name);
            const flat_rhi = try std.fmt.allocPrint(alloc, "{s}.rhi", .{flat_stem});
            const flat_bc = try std.fmt.allocPrint(alloc, "{s}.bc", .{flat_stem});
            try std.testing.expectError(error.FileNotFound, std.Io.Dir.access(.cwd(), io, flat_rhi, .{}));
            try std.testing.expectError(error.FileNotFound, std.Io.Dir.access(.cwd(), io, flat_bc, .{}));
        }
    }
}

test "boot store: boot artifacts are not flat at the store root" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = std.testing.io;

    var root = std.Io.Dir.cwd().openDir(io, store_dir, .{ .iterate = true }) catch |err| {
        std.debug.print("cannot open boot store '{s}': {}\n", .{ store_dir, err });
        return err;
    };
    defer root.close(io);

    var it = root.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind != .file) continue;
        try std.testing.expect(!std.mem.endsWith(u8, entry.name, ".rhi"));
        try std.testing.expect(!std.mem.endsWith(u8, entry.name, ".bc"));
    }

    for (boot_packages.packages) |pkg| {
        for (pkg.exposed_modules) |module_name| {
            const stem = try moduleArtifactStem(alloc, store_dir, module_name);
            const rhi_path = try std.fmt.allocPrint(alloc, "{s}.rhi", .{stem});
            const bc_path = try std.fmt.allocPrint(alloc, "{s}.bc", .{stem});

            const rhi_at_root = blk: {
                std.Io.Dir.access(.cwd(), io, rhi_path, .{}) catch break :blk false;
                break :blk true;
            };
            try std.testing.expect(!rhi_at_root);

            const bc_at_root = blk: {
                std.Io.Dir.access(.cwd(), io, bc_path, .{}) catch break :blk false;
                break :blk true;
            };
            try std.testing.expect(!bc_at_root);
        }
    }
}
