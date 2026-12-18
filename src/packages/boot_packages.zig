//! Boot-package manifest shared between the build script and the compiler.
//!
//! The three-layer boot stack (`rhc-prim` → `rhc-internal` → `base`) is
//! described once here so that `build.zig` (which generates package
//! descriptors and the boot-store layout) and `rhc` (which places artifacts
//! and looks up exposed modules) cannot drift apart.
//!
//! This file deliberately depends only on `std`: `build.zig` imports it at
//! build-graph construction time, outside the compiler module graph.
//!
//! References:
//! - `docs/decisions/0008-rhc-internal-package-ecosystem.md`
//! - GitHub issue: https://github.com/adinapoli/rusholme/issues/837
//! - Follow-ups:
//!   - REPL cached boot loading / `ModIface` import serialization:
//!     https://github.com/adinapoli/rusholme/issues/1044
//!   - version negotiation, duplicate-module policy, prefix-aware tests:
//!     https://github.com/adinapoli/rusholme/issues/1045
//!   - cache-only linking (boot source-prepend removal):
//!     https://github.com/adinapoli/rusholme/issues/840

const std = @import("std");

/// Version shared by every boot package. Must match `build.zig`'s
/// `compiler_version`; the build script enforces this with a compile-time
/// assertion.
pub const version = "0.1.0";

/// One boot package and its metadata.
pub const Package = struct {
    /// Package name, e.g. `"rhc-prim"`.
    name: []const u8,
    /// Package version, e.g. `"0.1.0"`.
    version: []const u8,
    /// Modules exposed by this package.
    exposed_modules: []const []const u8,
    /// Direct dependencies in `name-version` form, e.g. `"rhc-prim-0.1.0"`.
    depends: []const []const u8,

    /// Return the package's directory name in the boot store:
    /// `<name>-<version>`. Caller owns the returned slice.
    pub fn dirName(self: Package, alloc: std.mem.Allocator) std.mem.Allocator.Error![]u8 {
        return std.fmt.allocPrint(alloc, "{s}-{s}", .{ self.name, self.version });
    }
};

/// The boot packages in dependency order (dependencies before dependents).
pub const packages = [_]Package{
    .{
        .name = "rhc-prim",
        .version = version,
        .exposed_modules = &.{"RHC.Prim"},
        .depends = &.{},
    },
    .{
        .name = "rhc-internal",
        .version = version,
        .exposed_modules = &.{"GHC.Base"},
        .depends = &.{"rhc-prim-0.1.0"},
    },
    .{
        .name = "base",
        .version = version,
        .exposed_modules = &.{
            "Data.Function",
            "Data.List",
            "Data.Maybe",
            "Data.Either",
            "Data.Char",
            "Data.Tuple",
            "Data.Ord",
            "Control.Monad",
            "Prelude",
        },
        .depends = &.{"rhc-internal-0.1.0"},
    },
};

/// Look up the boot package exposing `module_name`, or `null` if the module
/// is not part of the boot stack.
pub fn packageForModule(module_name: []const u8) ?Package {
    for (&packages) |*pkg| {
        for (pkg.exposed_modules) |exposed| {
            if (std.mem.eql(u8, exposed, module_name)) return pkg.*;
        }
    }
    return null;
}

fn packageIndex(name: []const u8) ?usize {
    for (&packages, 0..) |*pkg, i| {
        if (std.mem.eql(u8, pkg.name, name)) return i;
    }
    return null;
}

test "boot packages cover all eleven boot modules exactly once" {
    const expected = [_][]const u8{
        "RHC.Prim",
        "GHC.Base",
        "Data.Function",
        "Data.Char",
        "Data.Either",
        "Data.List",
        "Data.Maybe",
        "Data.Ord",
        "Data.Tuple",
        "Control.Monad",
        "Prelude",
    };

    var seen = std.StringHashMapUnmanaged(void){};
    defer seen.deinit(std.testing.allocator);

    var module_count: usize = 0;
    for (packages) |pkg| {
        try std.testing.expectEqualStrings(version, pkg.version);
        for (pkg.exposed_modules) |module_name| {
            module_count += 1;
            const gop = try seen.getOrPut(std.testing.allocator, module_name);
            try std.testing.expect(!gop.found_existing);
            const owner = packageForModule(module_name) orelse return error.TestUnexpectedResult;
            try std.testing.expectEqualStrings(pkg.name, owner.name);
        }
    }

    try std.testing.expectEqual(expected.len, module_count);
    for (expected) |module_name| {
        try std.testing.expect(seen.contains(module_name));
    }
}

test "boot packages have acyclic dependency order with matching versions" {
    var seen_names = std.StringHashMapUnmanaged(void){};
    defer seen_names.deinit(std.testing.allocator);

    for (packages, 0..) |pkg, pkg_idx| {
        const gop = try seen_names.getOrPut(std.testing.allocator, pkg.name);
        try std.testing.expect(!gop.found_existing);

        for (pkg.depends) |dep| {
            const dash = std.mem.lastIndexOfScalar(u8, dep, '-') orelse
                return error.TestUnexpectedResult;
            const dep_name = dep[0..dash];
            const dep_version = dep[dash + 1 ..];
            const dep_idx = packageIndex(dep_name) orelse return error.TestUnexpectedResult;
            try std.testing.expectEqualStrings(version, dep_version);
            try std.testing.expectEqualStrings(dep_version, packages[dep_idx].version);
            // Manifest packages are ordered dependencies-first; a dependency
            // pointing forward would mean either a cycle or a misordered entry.
            try std.testing.expect(dep_idx < pkg_idx);
        }
    }
}

test "boot package dirName uses <name>-<version>" {
    const pkg = packageForModule("Data.Maybe") orelse return error.TestUnexpectedResult;
    const dir = try pkg.dirName(std.testing.allocator);
    defer std.testing.allocator.free(dir);
    try std.testing.expectEqualStrings("base-0.1.0", dir);
}
