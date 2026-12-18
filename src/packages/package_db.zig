//! Package-database discovery and package visibility selection.
//!
//! This is the pure metadata layer behind GHC-compatible package flags
//! (`-hide-all-packages`, `-package`, `-package-id`, `-this-unit-id`).
//! It scans descriptor-bearing package-layout DB roots into owned
//! `Package{desc, install_dir}` entries, retains legacy flat DB roots, and
//! supplements missing boot packages from the shared boot manifest so
//! compilation still has metadata when the pre-built store is absent.
//!
//! Package identity is `<name>-<version>` per the package-ecosystem
//! design; descriptors have no separate unit-id field (see #837/#653).
//! Duplicate names/versions and multi-version selection are deterministic
//! first-match in scan order until the policy is designed in #1045.
//!
//! References:
//! - `docs/decisions/0008-rhc-internal-package-ecosystem.md`
//! - `docs/decisions/658-cabal-compatibility.md`
//! - GitHub issue: https://github.com/adinapoli/rusholme/issues/1032
//! - Follow-up: https://github.com/adinapoli/rusholme/issues/1045

const std = @import("std");
const descriptor = @import("descriptor.zig");
const boot_packages = @import("boot_packages.zig");

// ── Package metadata ──────────────────────────────────────────────────────

/// A discovered package: its parsed descriptor and (for package-layout DBs)
/// the directory holding its artifacts.
pub const Package = struct {
    desc: descriptor.PackageDescriptor,
    /// Directory containing the package's `.rhi`/`.bc` artifacts, or `null`
    /// for metadata-only boot-manifest fallback entries.
    install_dir: ?[]const u8,

    pub fn deinit(self: *Package, alloc: std.mem.Allocator) void {
        self.desc.deinit(alloc);
        if (self.install_dir) |dir| alloc.free(dir);
        self.* = undefined;
    }

    /// Allocate this package's `<name>-<version>` unit id.
    pub fn unitId(self: *const Package, alloc: std.mem.Allocator) std.mem.Allocator.Error![]u8 {
        return std.fmt.allocPrint(alloc, "{s}-{s}", .{ self.desc.name, self.desc.version });
    }

    /// True when `unit_id` is exactly `<name>-<version>` for this package.
    pub fn unitIdEquals(self: *const Package, unit_id: []const u8) bool {
        const name = self.desc.name;
        const version = self.desc.version;
        return unit_id.len == name.len + 1 + version.len and
            std.mem.startsWith(u8, unit_id, name) and
            unit_id[name.len] == '-' and
            std.mem.eql(u8, unit_id[name.len + 1 ..], version);
    }
};

/// A unit id is valid when it is non-empty and contains no whitespace,
/// control characters, or path separators.
pub fn isValidUnitId(unit_id: []const u8) bool {
    if (unit_id.len == 0) return false;
    for (unit_id) |ch| {
        if (ch < 0x20 or ch == 0x7f) return false;
        if (std.ascii.isWhitespace(ch)) return false;
        if (ch == '/' or ch == '\\') return false;
    }
    return true;
}

// ── Selection ─────────────────────────────────────────────────────────────

/// Driver package-selection flags.
pub const Selection = struct {
    hide_all_packages: bool = false,
    packages: []const []const u8 = &.{},
    package_ids: []const []const u8 = &.{},
    this_unit_id: ?[]const u8 = null,
    /// RHC has no user package database; retained so the GHC-compatible
    /// driver can record `-no-user-package-db` (no-op).
    no_user_package_db: bool = false,
};

/// Typed selection failures; the compiler maps these to diagnostic codes
/// E018/E020/E021.
pub const SelectionError = error{
    PackageNotFound,
    PackageIdNotFound,
    InvalidUnitId,
    UnitIdCollision,
};

pub const ResolveError = SelectionError || std.mem.Allocator.Error;

/// The exposed-package set produced from a `Selection`.
///
/// Keys are owned `<name>-<version>` unit ids; `deinit` frees them.
pub const ResolvedSelection = struct {
    alloc: std.mem.Allocator,
    exposed: std.StringHashMapUnmanaged(bool) = .empty,

    pub fn deinit(self: *ResolvedSelection) void {
        var it = self.exposed.keyIterator();
        while (it.next()) |key| self.alloc.free(key.*);
        self.exposed.deinit(self.alloc);
        self.* = undefined;
    }

    pub fn containsUnitId(self: *const ResolvedSelection, unit_id: []const u8) bool {
        return self.exposed.get(unit_id) orelse false;
    }

    pub fn isPackageExposed(self: *const ResolvedSelection, pkg: *const Package) bool {
        var it = self.exposed.keyIterator();
        while (it.next()) |key| {
            if (pkg.unitIdEquals(key.*)) return self.exposed.get(key.*) orelse false;
        }
        return false;
    }

    fn exposePackage(self: *ResolvedSelection, pkg: *const Package) !void {
        const unit_id = try pkg.unitId(self.alloc);
        if (self.exposed.contains(unit_id)) {
            self.alloc.free(unit_id);
            return;
        }
        errdefer self.alloc.free(unit_id);
        try self.exposed.put(self.alloc, unit_id, true);
    }
};

/// Resolve driver flags against `registry` into the exposed-package set.
///
/// Without `hide_all_packages`, every registered package is exposed. Under
/// `hide_all_packages`, only packages named by `-package`/`-package-id` are
/// exposed. Explicit exposure does not expose `depends`; dependencies are
/// preloaded for codegen/linking but remain hidden from user imports.
///
/// `this_unit_id` is validated for charset and rejected when it collides
/// with any known package unit id, regardless of exposure.
pub fn resolveSelection(
    alloc: std.mem.Allocator,
    registry: *const Registry,
    selection: Selection,
) ResolveError!ResolvedSelection {
    var resolved = ResolvedSelection{ .alloc = alloc };
    errdefer resolved.deinit();

    if (selection.this_unit_id) |unit_id| {
        if (!isValidUnitId(unit_id)) return error.InvalidUnitId;
        if (registry.findByUnitId(unit_id) != null) return error.UnitIdCollision;
    }

    if (!selection.hide_all_packages) {
        for (registry.packages.items) |*pkg| {
            try resolved.exposePackage(pkg);
        }
    }

    for (selection.packages) |name| {
        const pkg = registry.findByName(name) orelse return error.PackageNotFound;
        try resolved.exposePackage(pkg);
    }

    for (selection.package_ids) |unit_id| {
        const pkg = registry.findByUnitId(unit_id) orelse return error.PackageIdNotFound;
        try resolved.exposePackage(pkg);
    }

    return resolved;
}

// ── Registry ──────────────────────────────────────────────────────────────

/// Descriptor-discovered package metadata plus retained flat DB roots.
pub const Registry = struct {
    alloc: std.mem.Allocator,
    packages: std.ArrayListUnmanaged(Package) = .empty,
    /// Legacy flat-layout DB roots (no descriptor-bearing subdirectories).
    flat_dbs: std.ArrayListUnmanaged([]const u8) = .empty,

    pub fn init(alloc: std.mem.Allocator) Registry {
        return .{ .alloc = alloc };
    }

    /// Load all package-layout DB roots, retain flat roots, and add
    /// boot-manifest fallback entries for any missing `<name>-<version>`.
    pub fn load(
        alloc: std.mem.Allocator,
        io: std.Io,
        package_dbs: []const []const u8,
    ) std.mem.Allocator.Error!Registry {
        var registry = Registry.init(alloc);
        errdefer registry.deinit();

        for (package_dbs) |db| {
            const has_layout = try registry.scanPackageDb(io, db);
            if (!has_layout) {
                const owned_db = try alloc.dupe(u8, db);
                errdefer alloc.free(owned_db);
                try registry.flat_dbs.append(alloc, owned_db);
            }
        }

        try registry.addBootManifestFallback();
        return registry;
    }

    pub fn deinit(self: *Registry) void {
        for (self.packages.items) |*pkg| pkg.deinit(self.alloc);
        self.packages.deinit(self.alloc);
        for (self.flat_dbs.items) |db| self.alloc.free(db);
        self.flat_dbs.deinit(self.alloc);
        self.* = undefined;
    }

    /// Scan `<db_root>/<dir>/*.rhc-pkg` package-layout entries. Returns
    /// whether any descriptor-bearing package directory was seen; unreadable
    /// directories and malformed descriptors are skipped as cache misses.
    fn scanPackageDb(
        self: *Registry,
        io: std.Io,
        db_root: []const u8,
    ) std.mem.Allocator.Error!bool {
        var root = std.Io.Dir.cwd().openDir(io, db_root, .{ .iterate = true }) catch return false;
        defer root.close(io);

        var found_descriptor = false;
        var root_it = root.iterate();
        while (root_it.next(io) catch null) |entry| {
            if (entry.kind != .directory) continue;

            const child_path = try std.fs.path.join(self.alloc, &.{ db_root, entry.name });
            defer self.alloc.free(child_path);

            var child = std.Io.Dir.cwd().openDir(io, child_path, .{ .iterate = true }) catch continue;
            defer child.close(io);

            var child_it = child.iterate();
            while (child_it.next(io) catch null) |file_entry| {
                if (file_entry.kind != .file) continue;
                if (!std.mem.endsWith(u8, file_entry.name, ".rhc-pkg")) continue;
                found_descriptor = true;

                const desc_path = try std.fs.path.join(self.alloc, &.{ child_path, file_entry.name });
                defer self.alloc.free(desc_path);

                const content = std.Io.Dir.readFileAlloc(
                    .cwd(),
                    io,
                    desc_path,
                    self.alloc,
                    .limited(1024 * 1024),
                ) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => continue,
                };
                defer self.alloc.free(content);

                const desc = descriptor.parse(self.alloc, content) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => continue,
                };
                var owned_desc = desc;
                errdefer owned_desc.deinit(self.alloc);

                const install_dir = try self.alloc.dupe(u8, child_path);
                errdefer self.alloc.free(install_dir);

                try self.packages.append(self.alloc, .{
                    .desc = owned_desc,
                    .install_dir = install_dir,
                });
            }
        }
        return found_descriptor;
    }

    fn hasPackageVersion(self: *const Registry, name: []const u8, version: []const u8) bool {
        for (self.packages.items) |pkg| {
            if (std.mem.eql(u8, pkg.desc.name, name) and
                std.mem.eql(u8, pkg.desc.version, version)) return true;
        }
        return false;
    }

    fn addBootManifestFallback(self: *Registry) std.mem.Allocator.Error!void {
        for (boot_packages.packages) |boot| {
            if (self.hasPackageVersion(boot.name, boot.version)) continue;
            var desc = try cloneBootDescriptor(self.alloc, boot);
            errdefer desc.deinit(self.alloc);
            try self.packages.append(self.alloc, .{
                .desc = desc,
                .install_dir = null,
            });
        }
    }

    /// First registered package with this name in scan order.
    /// Duplicate policy is tracked in #1045.
    pub fn findByName(self: *const Registry, name: []const u8) ?*const Package {
        for (self.packages.items) |*pkg| {
            if (std.mem.eql(u8, pkg.desc.name, name)) return pkg;
        }
        return null;
    }

    /// First registered package whose `<name>-<version>` matches `unit_id`.
    /// Duplicate policy is tracked in #1045.
    pub fn findByUnitId(self: *const Registry, unit_id: []const u8) ?*const Package {
        for (self.packages.items) |*pkg| {
            if (pkg.unitIdEquals(unit_id)) return pkg;
        }
        return null;
    }

    /// First registered package whose descriptor exposes `module_name`.
    pub fn findExposingModule(self: *const Registry, module_name: []const u8) ?*const Package {
        for (self.packages.items) |*pkg| {
            for (pkg.desc.exposed_modules) |exposed| {
                if (std.mem.eql(u8, exposed, module_name)) return pkg;
            }
        }
        return null;
    }
};

fn cloneBootDescriptor(
    alloc: std.mem.Allocator,
    boot: boot_packages.Package,
) std.mem.Allocator.Error!descriptor.PackageDescriptor {
    const name = try alloc.dupe(u8, boot.name);
    errdefer alloc.free(name);
    const version = try alloc.dupe(u8, boot.version);
    errdefer alloc.free(version);
    const exposed_modules = try dupeStringSlice(alloc, boot.exposed_modules);
    errdefer freeStringSlice(alloc, exposed_modules);
    const depends = try dupeStringSlice(alloc, boot.depends);
    errdefer freeStringSlice(alloc, depends);
    return .{
        .name = name,
        .version = version,
        .exposed_modules = exposed_modules,
        .depends = depends,
    };
}

fn dupeStringSlice(
    alloc: std.mem.Allocator,
    items: []const []const u8,
) std.mem.Allocator.Error![]const []const u8 {
    const out = try alloc.alloc([]const u8, items.len);
    var initialized: usize = 0;
    errdefer {
        for (out[0..initialized]) |item| alloc.free(item);
        alloc.free(out);
    }
    for (items, 0..) |item, i| {
        out[i] = try alloc.dupe(u8, item);
        initialized = i + 1;
    }
    return out;
}

fn freeStringSlice(alloc: std.mem.Allocator, items: []const []const u8) void {
    for (items) |item| alloc.free(item);
    alloc.free(items);
}

// ── Tests ─────────────────────────────────────────────────────────────────

fn tmpDirPath(alloc: std.mem.Allocator, tmp: *std.testing.TmpDir) ![]const u8 {
    // realPathFileAlloc returns [:0]u8; free the sentinel slice as-is and
    // return a plain []u8 for callers.
    const path_z = try std.Io.Dir.realPathFileAlloc(tmp.dir, std.testing.io, ".", alloc);
    defer alloc.free(path_z);
    return alloc.dupe(u8, path_z);
}

fn writeTestPackage(
    alloc: std.mem.Allocator,
    io: std.Io,
    dir: std.Io.Dir,
    pkg_dir: []const u8,
    desc: descriptor.PackageDescriptor,
) !void {
    try dir.createDirPath(io, pkg_dir);
    const content = try descriptor.format(desc, alloc);
    defer alloc.free(content);
    const file_name = try std.fmt.allocPrint(alloc, "{s}-{s}.rhc-pkg", .{
        desc.name,
        desc.version,
    });
    defer alloc.free(file_name);
    const rel = try std.fs.path.join(alloc, &.{ pkg_dir, file_name });
    defer alloc.free(rel);
    try dir.writeFile(io, .{ .sub_path = rel, .data = content });
}

fn expectExposedModules(
    expected: []const []const u8,
    actual: []const []const u8,
) !void {
    try std.testing.expectEqual(expected.len, actual.len);
    for (expected, actual) |e, a| try std.testing.expectEqualStrings(e, a);
}

fn expectDepends(
    expected: []const []const u8,
    actual: []const []const u8,
) !void {
    try std.testing.expectEqual(expected.len, actual.len);
    for (expected, actual) |e, a| try std.testing.expectEqualStrings(e, a);
}

test "package_db: isValidUnitId rejects empty, whitespace, control, and path separators" {
    try std.testing.expect(isValidUnitId("base-0.1.0"));
    try std.testing.expect(isValidUnitId("main-1.0"));
    try std.testing.expect(isValidUnitId("pkg_name+rev.2"));

    try std.testing.expect(!isValidUnitId(""));
    try std.testing.expect(!isValidUnitId("base 0.1.0"));
    try std.testing.expect(!isValidUnitId("base\t0.1.0"));
    try std.testing.expect(!isValidUnitId("base\n0.1.0"));
    try std.testing.expect(!isValidUnitId("base\x01"));
    try std.testing.expect(!isValidUnitId("base\x7f"));
    try std.testing.expect(!isValidUnitId("base/0.1.0"));
    try std.testing.expect(!isValidUnitId("base\\0.1.0"));
}

test "package_db: load scans package-layout descriptors and boot fallback" {
    const alloc = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();

    const tmp_root = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_root);

    try writeTestPackage(alloc, io, tmp.dir, "my-pkg-2.0", .{
        .name = "my-pkg",
        .version = "2.0",
        .exposed_modules = &.{ "My.Mod", "My.Other" },
        .depends = &.{"base-0.1.0"},
    });
    try writeTestPackage(alloc, io, tmp.dir, "base-0.1.0", .{
        .name = "base",
        .version = "0.1.0",
        .exposed_modules = &.{ "Prelude", "Custom.Base" },
        .depends = &.{"rhc-internal-0.1.0"},
    });
    // A stale root-level artifact must not make this a flat DB.
    try tmp.dir.writeFile(io, .{ .sub_path = "Stale.rhi", .data = "stale" });

    var registry = try Registry.load(alloc, io, &.{tmp_root});
    defer registry.deinit();

    try std.testing.expectEqual(@as(usize, 0), registry.flat_dbs.items.len);

    const my_pkg = registry.findByName("my-pkg") orelse return error.TestUnexpectedResult;
    try std.testing.expectEqualStrings("2.0", my_pkg.desc.version);
    try expectExposedModules(&.{ "My.Mod", "My.Other" }, my_pkg.desc.exposed_modules);
    try expectDepends(&.{"base-0.1.0"}, my_pkg.desc.depends);
    const my_install_dir = try std.fs.path.join(alloc, &.{ tmp_root, "my-pkg-2.0" });
    defer alloc.free(my_install_dir);
    try std.testing.expectEqualStrings(my_install_dir, my_pkg.install_dir.?);

    const my_by_id = registry.findByUnitId("my-pkg-2.0") orelse return error.TestUnexpectedResult;
    try std.testing.expectEqual(my_pkg, my_by_id);

    // base came from the descriptor, not the boot-manifest fallback.
    const base = registry.findByName("base") orelse return error.TestUnexpectedResult;
    try std.testing.expectEqual(base, registry.findByUnitId("base-0.1.0").?);
    try expectExposedModules(&.{ "Prelude", "Custom.Base" }, base.desc.exposed_modules);
    const base_dir = try std.fs.path.join(alloc, &.{ tmp_root, "base-0.1.0" });
    defer alloc.free(base_dir);
    try std.testing.expectEqualStrings(base_dir, base.install_dir.?);

    var base_count: usize = 0;
    for (registry.packages.items) |pkg| {
        if (std.mem.eql(u8, pkg.desc.name, "base") and
            std.mem.eql(u8, pkg.desc.version, "0.1.0")) base_count += 1;
    }
    try std.testing.expectEqual(@as(usize, 1), base_count);

    // Missing boot packages still get metadata-only fallback entries.
    const rhc_prim = registry.findByName("rhc-prim") orelse return error.TestUnexpectedResult;
    try std.testing.expect(rhc_prim.install_dir == null);
    const rhc_internal = registry.findByName("rhc-internal") orelse return error.TestUnexpectedResult;
    try std.testing.expect(rhc_internal.install_dir == null);

    try std.testing.expectEqual(my_pkg, registry.findExposingModule("My.Mod").?);
    try std.testing.expectEqual(base, registry.findExposingModule("Prelude").?);
    try std.testing.expectEqual(base, registry.findExposingModule("Custom.Base").?);
    try std.testing.expect(registry.findExposingModule("No.Such.Module") == null);
    try std.testing.expect(registry.findByName("nope") == null);
    try std.testing.expect(registry.findByUnitId("base-9.9") == null);
}

test "package_db: flat DB roots are retained and skipped for descriptors" {
    const alloc = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();

    const flat_root = try tmpDirPath(alloc, &tmp);
    defer alloc.free(flat_root);

    try tmp.dir.writeFile(io, .{ .sub_path = "Prelude.rhi", .data = "flat" });

    var registry = try Registry.load(alloc, io, &.{flat_root});
    defer registry.deinit();

    try std.testing.expectEqual(@as(usize, 1), registry.flat_dbs.items.len);
    try std.testing.expectEqualStrings(flat_root, registry.flat_dbs.items[0]);
    try std.testing.expectEqual(boot_packages.packages.len, registry.packages.items.len);
    for (registry.packages.items) |pkg| {
        try std.testing.expect(pkg.install_dir == null);
    }
    try std.testing.expect(registry.findExposingModule("Prelude") != null);
}

test "package_db: boot fallback fills missing packages when store is absent" {
    const alloc = std.testing.allocator;
    const io = std.testing.io;

    var registry = try Registry.load(alloc, io, &.{});
    defer registry.deinit();

    try std.testing.expectEqual(@as(usize, 0), registry.flat_dbs.items.len);
    try std.testing.expectEqual(boot_packages.packages.len, registry.packages.items.len);

    for (boot_packages.packages) |boot| {
        const pkg = registry.findByName(boot.name) orelse return error.TestUnexpectedResult;
        try std.testing.expectEqualStrings(boot.version, pkg.desc.version);
        try expectExposedModules(boot.exposed_modules, pkg.desc.exposed_modules);
        try expectDepends(boot.depends, pkg.desc.depends);
        try std.testing.expect(pkg.install_dir == null);

        const unit_id = try pkg.unitId(alloc);
        defer alloc.free(unit_id);
        const expected_unit_id = try std.fmt.allocPrint(alloc, "{s}-{s}", .{
            boot.name,
            boot.version,
        });
        defer alloc.free(expected_unit_id);
        try std.testing.expectEqualStrings(expected_unit_id, unit_id);
        try std.testing.expectEqual(pkg, registry.findByUnitId(unit_id).?);

        for (boot.exposed_modules) |module_name| {
            try std.testing.expectEqual(pkg, registry.findExposingModule(module_name).?);
        }
    }
}

test "package_db: malformed descriptors are skipped without flattening layout" {
    const alloc = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();

    const tmp_root = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_root);

    try tmp.dir.createDirPath(io, "broken-1.0");
    try tmp.dir.writeFile(io, .{
        .sub_path = "broken-1.0/broken-1.0.rhc-pkg",
        .data = "this is not a package descriptor\n",
    });
    try writeTestPackage(alloc, io, tmp.dir, "good-1.0", .{
        .name = "good",
        .version = "1.0",
        .exposed_modules = &.{"Good.Mod"},
        .depends = &.{},
    });

    var registry = try Registry.load(alloc, io, &.{tmp_root});
    defer registry.deinit();

    try std.testing.expectEqual(@as(usize, 0), registry.flat_dbs.items.len);
    try std.testing.expect(registry.findByName("broken") == null);
    const good = registry.findByName("good") orelse return error.TestUnexpectedResult;
    try std.testing.expectEqual(good, registry.findExposingModule("Good.Mod").?);
    try std.testing.expect(registry.findByName("base") != null);
}

test "package_db: resolveSelection exposes all by default and hides when requested" {
    const alloc = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();

    const tmp_root = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_root);

    try writeTestPackage(alloc, io, tmp.dir, "my-pkg-2.0", .{
        .name = "my-pkg",
        .version = "2.0",
        .exposed_modules = &.{"My.Mod"},
        .depends = &.{"base-0.1.0"},
    });

    var registry = try Registry.load(alloc, io, &.{tmp_root});
    defer registry.deinit();

    const base = registry.findByName("base") orelse return error.TestUnexpectedResult;
    const internal = registry.findByName("rhc-internal") orelse return error.TestUnexpectedResult;
    const my_pkg = registry.findByName("my-pkg") orelse return error.TestUnexpectedResult;

    {
        var resolved = try resolveSelection(alloc, &registry, .{});
        defer resolved.deinit();
        try std.testing.expect(resolved.containsUnitId("base-0.1.0"));
        try std.testing.expect(resolved.containsUnitId("rhc-internal-0.1.0"));
        try std.testing.expect(resolved.containsUnitId("my-pkg-2.0"));
        try std.testing.expect(resolved.isPackageExposed(base));
        try std.testing.expect(resolved.isPackageExposed(internal));
        try std.testing.expect(resolved.isPackageExposed(my_pkg));
    }
    {
        var resolved = try resolveSelection(alloc, &registry, .{
            .hide_all_packages = true,
        });
        defer resolved.deinit();
        try std.testing.expectEqual(@as(usize, 0), resolved.exposed.count());
        try std.testing.expect(!resolved.isPackageExposed(base));
    }
    {
        var resolved = try resolveSelection(alloc, &registry, .{
            .hide_all_packages = true,
            .packages = &.{"base"},
        });
        defer resolved.deinit();
        try std.testing.expect(resolved.isPackageExposed(base));
        try std.testing.expect(!resolved.isPackageExposed(internal));
        try std.testing.expect(!resolved.isPackageExposed(my_pkg));
    }
    {
        var resolved = try resolveSelection(alloc, &registry, .{
            .hide_all_packages = true,
            .package_ids = &.{"my-pkg-2.0"},
        });
        defer resolved.deinit();
        try std.testing.expect(resolved.isPackageExposed(my_pkg));
        try std.testing.expect(!resolved.isPackageExposed(base));
        try std.testing.expect(!resolved.isPackageExposed(internal));
    }
}

test "package_db: resolveSelection reports typed selection errors" {
    const alloc = std.testing.allocator;
    const io = std.testing.io;

    var registry = try Registry.load(alloc, io, &.{});
    defer registry.deinit();

    try std.testing.expectError(error.PackageNotFound, resolveSelection(alloc, &registry, .{
        .hide_all_packages = true,
        .packages = &.{"missing"},
    }));
    try std.testing.expectError(error.PackageIdNotFound, resolveSelection(alloc, &registry, .{
        .hide_all_packages = true,
        .package_ids = &.{"missing-1.0"},
    }));
    try std.testing.expectError(error.InvalidUnitId, resolveSelection(alloc, &registry, .{
        .hide_all_packages = true,
        .this_unit_id = "",
    }));
    try std.testing.expectError(error.InvalidUnitId, resolveSelection(alloc, &registry, .{
        .hide_all_packages = true,
        .this_unit_id = "bad id",
    }));
    try std.testing.expectError(error.InvalidUnitId, resolveSelection(alloc, &registry, .{
        .hide_all_packages = true,
        .this_unit_id = "bad/id",
    }));
    try std.testing.expectError(error.UnitIdCollision, resolveSelection(alloc, &registry, .{
        .hide_all_packages = true,
        .this_unit_id = "base-0.1.0",
    }));
    try std.testing.expectError(error.UnitIdCollision, resolveSelection(alloc, &registry, .{
        .hide_all_packages = true,
        .this_unit_id = "rhc-prim-0.1.0",
    }));

    var resolved = try resolveSelection(alloc, &registry, .{
        .hide_all_packages = true,
        .packages = &.{"base"},
        .this_unit_id = "main-1.0",
        .no_user_package_db = true,
    });
    defer resolved.deinit();
    try std.testing.expect(resolved.containsUnitId("base-0.1.0"));
    try std.testing.expect(!resolved.containsUnitId("main-1.0"));
}

test "package_db: duplicate packages resolve first-match by database order" {
    const alloc = std.testing.allocator;
    const io = std.testing.io;

    var tmp1 = std.testing.tmpDir(.{});
    defer tmp1.cleanup();
    var tmp2 = std.testing.tmpDir(.{});
    defer tmp2.cleanup();

    const root1 = try tmpDirPath(alloc, &tmp1);
    defer alloc.free(root1);
    const root2 = try tmpDirPath(alloc, &tmp2);
    defer alloc.free(root2);

    try writeTestPackage(alloc, io, tmp1.dir, "dup-1.0", .{
        .name = "dup",
        .version = "1.0",
        .exposed_modules = &.{ "Dup.One", "Dup.Shared" },
        .depends = &.{},
    });
    try writeTestPackage(alloc, io, tmp2.dir, "dup-1.0", .{
        .name = "dup",
        .version = "1.0",
        .exposed_modules = &.{ "Dup.Two", "Dup.Shared" },
        .depends = &.{},
    });

    var registry = try Registry.load(alloc, io, &.{ root1, root2 });
    defer registry.deinit();

    const first_dir = try std.fs.path.join(alloc, &.{ root1, "dup-1.0" });
    defer alloc.free(first_dir);
    const second_dir = try std.fs.path.join(alloc, &.{ root2, "dup-1.0" });
    defer alloc.free(second_dir);

    const first = registry.findByName("dup") orelse return error.TestUnexpectedResult;
    try std.testing.expectEqualStrings(first_dir, first.install_dir.?);
    try std.testing.expectEqual(first, registry.findByUnitId("dup-1.0").?);
    try std.testing.expectEqual(first, registry.findExposingModule("Dup.Shared").?);

    const second = registry.findExposingModule("Dup.Two") orelse return error.TestUnexpectedResult;
    try std.testing.expectEqualStrings(second_dir, second.install_dir.?);
}
