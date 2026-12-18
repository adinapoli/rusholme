//! GHC/Cabal-compatible CLI shell for `rhc` (#1029).
//!
//! Provides the query flags and driver invocation contract that Cabal's
//! `ghc` flavour probes and uses when building packages, mapped onto the
//! existing `cmdBuild` pipeline.  This is a compatibility *shell* over rhc's
//! pipeline, not an implementation of GHC semantics:
//!
//! - Query mode: `--numeric-version`, `--info`, `--supported-languages`,
//!   `--supported-extensions`, `--print-libdir`, `--print-global-package-db`,
//!   and `--show-options`.  Cabal's probes pass `-package-env=-` and
//!   `-hide-all-packages` alongside these; both are tolerated.
//! - Driver mode: `--make` (default), `-c`, `@response-file`, and the GHC
//!   flag set Cabal emits are parsed into `DriverOptions` and mapped to
//!   `cmdBuild`.  Package-database stack flags (`-clear-package-db`,
//!   `-global-package-db`, `-user-package-db`, `-package-db`,
//!   `-no-user-package-db`, `-no-global-package-db`) are applied sequentially
//!   in GHC order after seeding from `RHC_PACKAGE_PATH`, falling back to
//!   `GHC_PACKAGE_PATH` (#1040, #1050).  Environment entries are top-to-bottom
//!   specific database paths (first entry wins); a trailing separator appends
//!   the default `[GlobalPackageDB]` below them.  POSIX splits on `:` and maps
//!   empty components to `"."`; Windows splits on `;`, drops empty components
//!   and strips paired surrounding quotes.  The resolved stack is searched for
//!   artifact lookup with the highest-precedence entry first.
//!   Package visibility and unit-id flags (`-hide-all-packages`, `-package`,
//!   `-package-id`, `-this-unit-id`) are passed to `compile_env` and enforced
//!   against descriptor-backed package metadata (#1032): hidden packages and
//!   unexposed modules are rejected for home imports, and `-this-unit-id` is
//!   validated/collision-checked and salted into home `.rhi` fingerprints.
//!   Environment-derived paths are validated eagerly by the CLI; explicit
//!   `-package-db` paths keep best-effort lookup-miss semantics (eager path
//!   validation tracked in #1059:
//!   https://github.com/adinapoli/rusholme/issues/1059), and
//!   `-clear-package-db` clears both env-derived entries and their validation
//!   metadata.  `-c` is compile-only: it sets `--no-link`, emits per-module
//!   `.bc` artifacts into the object directory (`-odir`, default `.`) and
//!   `.rhi` artifacts into the interface directory (`-hidir`, default `.`),
//!   does not produce an executable, and rejects `-o`.  Output directories
//!   follow GHC's ordered `setOutputDir` semantics: `-outputdir` sets object,
//!   interface, HIE and stub directories at that point, later specific flags
//!   override only their own directory, and a later `-outputdir` overrides
//!   earlier specific flags.  `-hiedir` and `-stubdir` are validated and
//!   recorded as no-ops because RHC emits no `.hie` or FFI stub artifacts
//!   (tracked in #1071).
//!   Canonical boot-package modules are compiled and linked but their `.rhi`
//!   and `.bc` files are excluded from user output directories; the bootstrap
//!   opts in with `rhc build --emit-boot-artifacts` (#1034).
//! - Unsupported codegen/link flags and unrecognised `-X<Extension>` flags
//!   are rejected with explicit diagnostics rather than silently ignored.
//!   `-XHaskell2010` selects the Haskell 2010 baseline without clearing
//!   explicit `-X<Name>` extension flags (matching GHC language-edition
//!   semantics); every `ast.LanguageExtension` advertised by
//!   `--supported-languages` is accepted as `-X<Name>`. CLI extensions are
//!   unioned into every source module parsed for the invocation.
//!   CPP activation is rejected explicitly: `-cpp` and `-XCPP` fail because
//!   rhc does not run a C preprocessor, and source-level `LANGUAGE CPP`
//!   pragmas are rejected by the parser (#1036 slice B). Cabal emits
//!   `-I<dir>`/`-optP<arg>` unconditionally even for Haskell-only builds, so
//!   both joined and separate forms are accepted as validated inert
//!   compatibility flags without being stored or forwarded (GHC ignores them
//!   when CPP is disabled). Foreign inputs (C/C++/Objective-C, assembly,
//!   objects, archives/shared libraries and Cmm) are rejected before
//!   path-existence checks with kind-specific diagnostics naming the input;
//!   only `.hs` Haskell sources are supported.
//!
//! Deliberately deferred (parsed and recorded, not yet enforced):
//! - package-DB stack flags control package-database artifact lookup and feed
//!   descriptor-based visibility resolution; source-prepended boot modules
//!   are still present even with an empty stack (including after
//!   `-clear-package-db`/`-no-global-package-db`), though home imports of
//!   hidden package-owned boot modules are rejected by #1032.
//! - transitive `--make` import chasing over `-i` paths,
//!   tracked in: https://github.com/adinapoli/rusholme/issues/1033
//! - `-static`, `-w`/`-W*` enforcement and precise `-f*` flag classification,
//!   tracked in: https://github.com/adinapoli/rusholme/issues/1035
//! - eager validation and diagnostics for explicit `-package-db` paths (#1059),
//!   tracked in: https://github.com/adinapoli/rusholme/issues/1059
//!
//! Real CPP preprocessing and C/asm/object/Cmm compilation remain out of
//! scope (tracked in: https://github.com/adinapoli/rusholme/issues/1036).
//! Allocations returned by this module use the caller's allocator, which is
//! expected to be an arena owned by the CLI invocation (or a test arena).

const std = @import("std");
const builtin = @import("builtin");
const ast = @import("../frontend/ast.zig");

const Allocator = std.mem.Allocator;
const Io = std.Io;
const Dir = Io.Dir;
const testing = std.testing;

pub const version = "0.1.0";

const max_response_file_depth = 16;
const max_response_file_bytes = 10 * 1024 * 1024;

// ── Query mode ──────────────────────────────────────────────────────────────

pub const QueryContext = struct {
    libdir: []const u8,
    global_package_db: []const u8,
};

pub const QueryOutcome = union(enum) {
    output: []const u8,
    @"error": []const u8,
};

pub const query_flags = [_][]const u8{
    "--numeric-version",
    "--info",
    "--supported-languages",
    "--supported-extensions",
    "--print-libdir",
    "--print-global-package-db",
    "--show-options",
};

pub fn handleQuery(allocator: Allocator, args: []const []const u8, ctx: QueryContext) error{OutOfMemory}!?QueryOutcome {
    var has_query = false;
    for (args) |arg| {
        for (query_flags) |flag| {
            if (std.mem.eql(u8, arg, flag)) {
                has_query = true;
                break;
            }
        }
        if (has_query) break;
    }
    if (!has_query) return null;

    var output: std.ArrayListUnmanaged(u8) = .empty;
    var owns_output = true;
    defer if (owns_output) output.deinit(allocator);

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (std.mem.eql(u8, arg, "--numeric-version")) {
            try output.appendSlice(allocator, version);
            try output.append(allocator, '\n');
        } else if (std.mem.eql(u8, arg, "--info")) {
            const text = try formatInfo(allocator, ctx);
            defer allocator.free(text);
            try output.appendSlice(allocator, text);
        } else if (std.mem.eql(u8, arg, "--supported-languages") or
            std.mem.eql(u8, arg, "--supported-extensions"))
        {
            const text = try formatSupportedLanguages(allocator);
            defer allocator.free(text);
            try output.appendSlice(allocator, text);
        } else if (std.mem.eql(u8, arg, "--print-libdir")) {
            try output.appendSlice(allocator, ctx.libdir);
            try output.append(allocator, '\n');
        } else if (std.mem.eql(u8, arg, "--print-global-package-db")) {
            try output.appendSlice(allocator, ctx.global_package_db);
            try output.append(allocator, '\n');
        } else if (std.mem.eql(u8, arg, "--show-options")) {
            const text = try formatShowOptions(allocator);
            defer allocator.free(text);
            try output.appendSlice(allocator, text);
        } else if (std.mem.eql(u8, arg, "-hide-all-packages") or
            std.mem.eql(u8, arg, "-package-env=-"))
        {
            // Package metadata flags tolerated by Cabal's query probes.
        } else if (std.mem.eql(u8, arg, "-package-env")) {
            if (i + 1 >= args.len) {
                return .{ .@"error" = try allocator.dupe(u8, "rhc: -package-env requires an argument") };
            }
            i += 1;
            const value = args[i];
            if (!std.mem.eql(u8, value, "-")) {
                return .{ .@"error" = try std.fmt.allocPrint(allocator, "rhc: unsupported package environment '{s}': only -package-env=- is supported", .{value}) };
            }
        } else if (std.mem.startsWith(u8, arg, "-package-env=")) {
            const value = arg["-package-env=".len..];
            if (!std.mem.eql(u8, value, "-")) {
                return .{ .@"error" = try std.fmt.allocPrint(allocator, "rhc: unsupported package environment '{s}': only -package-env=- is supported", .{value}) };
            }
        } else {
            return .{ .@"error" = try std.fmt.allocPrint(allocator, "rhc: unsupported argument in query mode: '{s}'", .{arg}) };
        }
    }

    const owned = try output.toOwnedSlice(allocator);
    owns_output = false;
    return .{ .output = owned };
}

pub fn formatInfo(allocator: Allocator, ctx: QueryContext) error{OutOfMemory}![]u8 {
    const target_platform = try platformTriple(allocator);
    defer allocator.free(target_platform);

    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);

    const entries = [_]struct { key: []const u8, value: []const u8 }{
        .{ .key = "Project name", .value = "The Rusholme Haskell Compiler" },
        .{ .key = "GHC version", .value = version },
        .{ .key = "Project version", .value = version },
        .{ .key = "Project Unit Id", .value = "rhc-0.1.0" },
        .{ .key = "Booter version", .value = version },
        .{ .key = "Stage", .value = "2" },
        .{ .key = "Build platform", .value = target_platform },
        .{ .key = "Host platform", .value = target_platform },
        .{ .key = "Target platform", .value = target_platform },
        .{ .key = "C compiler command", .value = "cc" },
        .{ .key = "C compiler flags", .value = "" },
        .{ .key = "C++ compiler command", .value = "c++" },
        .{ .key = "C++ compiler flags", .value = "" },
        .{ .key = "C compiler link flags", .value = "" },
        .{ .key = "ld command", .value = "ld" },
        .{ .key = "ld flags", .value = "" },
        .{ .key = "ar command", .value = "ar" },
        .{ .key = "strip command", .value = "strip" },
        .{ .key = "Support Backpack", .value = "NO" },
        .{ .key = "Uses unit IDs", .value = "YES" },
        .{ .key = "Have interpreter", .value = "NO" },
        .{ .key = "Object splitting supported", .value = "NO" },
        .{ .key = "Have native code generator", .value = "YES" },
        .{ .key = "Support SMP", .value = "NO" },
        .{ .key = "Tables next to code", .value = "YES" },
        .{ .key = "RTS ways", .value = "v" },
        .{ .key = "Leading underscore", .value = "NO" },
        .{ .key = "Debug on", .value = "False" },
        .{ .key = "LibDir", .value = ctx.libdir },
        .{ .key = "Global Package DB", .value = ctx.global_package_db },
        .{ .key = "Dynamic way supported", .value = "NO" },
        .{ .key = "Profiling way supported", .value = "NO" },
        .{ .key = "Debug way supported", .value = "NO" },
    };

    try out.append(allocator, '[');
    for (entries, 0..) |entry, idx| {
        if (idx != 0) try out.append(allocator, ',');
        try out.append(allocator, '(');
        try appendHaskellString(allocator, &out, entry.key);
        try out.append(allocator, ',');
        try appendHaskellString(allocator, &out, entry.value);
        try out.append(allocator, ')');
    }
    try out.appendSlice(allocator, "]\n");
    return out.toOwnedSlice(allocator);
}

fn appendHaskellString(allocator: Allocator, out: *std.ArrayListUnmanaged(u8), value: []const u8) error{OutOfMemory}!void {
    const hex = "0123456789abcdef";
    try out.append(allocator, '"');
    for (value) |c| {
        switch (c) {
            '\\' => try out.appendSlice(allocator, "\\\\"),
            '"' => try out.appendSlice(allocator, "\\\""),
            '\n' => try out.appendSlice(allocator, "\\n"),
            '\r' => try out.appendSlice(allocator, "\\r"),
            '\t' => try out.appendSlice(allocator, "\\t"),
            0...8, 0x0b, 0x0c, 0x0e...0x1f, 0x7f => {
                try out.appendSlice(allocator, "\\x");
                try out.append(allocator, hex[c >> 4]);
                try out.append(allocator, hex[c & 0x0f]);
                try out.appendSlice(allocator, "\\&");
            },
            else => try out.append(allocator, c),
        }
    }
    try out.append(allocator, '"');
}

pub fn formatSupportedLanguages(allocator: Allocator) error{OutOfMemory}![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);
    try out.appendSlice(allocator, "Haskell2010\n");
    inline for (std.meta.fields(ast.LanguageExtension)) |field| {
        try out.appendSlice(allocator, field.name);
        try out.append(allocator, '\n');
    }
    return out.toOwnedSlice(allocator);
}

/// Comma-separated list of every `-X` spelling accepted on the command line.
const supported_extension_flags = blk: {
    var list: []const u8 = "-XHaskell2010";
    for (std.meta.fields(ast.LanguageExtension)) |field| {
        list = list ++ ", -X" ++ field.name;
    }
    break :blk list;
};

const show_options = [_][]const u8{
    "--numeric-version",
    "--info",
    "--supported-languages",
    "--supported-extensions",
    "--print-libdir",
    "--print-global-package-db",
    "--show-options",
    "--make",
    "-c",
    "-no-link",
    "-o",
    "-O",
    "-O0",
    "-O1",
    "-O2",
    "-package-db",
    "-clear-package-db",
    "-global-package-db",
    "-user-package-db",
    "-package",
    "-package-id",
    "-package-env",
    "-hide-all-packages",
    "-this-unit-id",
    "-no-user-package-db",
    "-no-global-package-db",
    "-outputdir",
    "-odir",
    "-hidir",
    "-hiedir",
    "-stubdir",
    "-i",
    "-I",
    "-optP",
    "-fbuilding-cabal-package",
    "-Wmissing-home-modules",
    "-w",
    "-W",
    "-v",
    "-j",
    "-static",
};

pub fn formatShowOptions(allocator: Allocator) error{OutOfMemory}![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(allocator);
    for (show_options) |opt| {
        try out.appendSlice(allocator, opt);
        try out.append(allocator, '\n');
    }
    try out.appendSlice(allocator, "-XHaskell2010\n");
    inline for (std.meta.fields(ast.LanguageExtension)) |field| {
        try out.appendSlice(allocator, "-X");
        try out.appendSlice(allocator, field.name);
        try out.append(allocator, '\n');
    }
    return out.toOwnedSlice(allocator);
}

fn platformTriple(allocator: Allocator) error{OutOfMemory}![]u8 {
    const arch: []const u8 = switch (builtin.cpu.arch) {
        .x86_64 => "x86_64",
        .aarch64 => "aarch64",
        .x86 => "i386",
        .arm => "arm",
        .riscv64 => "riscv64",
        else => @tagName(builtin.cpu.arch),
    };
    const os: []const u8 = switch (builtin.os.tag) {
        .linux => "linux",
        .macos => "osx",
        .windows => "windows",
        .freebsd => "freebsd",
        .netbsd => "netbsd",
        .openbsd => "openbsd",
        else => @tagName(builtin.os.tag),
    };
    return std.fmt.allocPrint(allocator, "{s}-unknown-{s}", .{ arch, os });
}

// ── Response files ──────────────────────────────────────────────────────────

pub const ExpandResult = union(enum) {
    ok: [][]const u8,
    @"error": []const u8,
};

const ExpandFailure = struct {
    kind: Kind,
    path: []const u8 = "",
    detail: []const u8 = "",

    const Kind = enum {
        file_not_found,
        cycle,
        too_deep,
        unterminated_quote,
        dangling_escape,
        read_error,
    };
};

const ExpandError = error{ OutOfMemory, ExpandFailed };

pub fn expandResponseFiles(allocator: Allocator, io: Io, args: []const []const u8) error{OutOfMemory}!ExpandResult {
    var out: std.ArrayListUnmanaged([]const u8) = .empty;
    var stack: std.ArrayListUnmanaged([]const u8) = .empty;
    var failure = ExpandFailure{ .kind = .file_not_found };
    expandArgs(allocator, io, args, ".", 0, &stack, &out, &failure) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.ExpandFailed => return .{ .@"error" = try formatExpandFailure(allocator, failure) },
    };
    return .{ .ok = try out.toOwnedSlice(allocator) };
}

fn formatExpandFailure(allocator: Allocator, failure: ExpandFailure) error{OutOfMemory}![]u8 {
    return switch (failure.kind) {
        .file_not_found => std.fmt.allocPrint(allocator, "rhc: response file not found: '{s}'", .{failure.path}),
        .cycle => std.fmt.allocPrint(allocator, "rhc: response file cycle detected involving '{s}'", .{failure.path}),
        .too_deep => std.fmt.allocPrint(allocator, "rhc: response files nested too deeply (max {d}) at '{s}'", .{ max_response_file_depth, failure.path }),
        .unterminated_quote => std.fmt.allocPrint(allocator, "rhc: unterminated quote in response file '{s}'", .{failure.path}),
        .dangling_escape => std.fmt.allocPrint(allocator, "rhc: trailing backslash in response file '{s}'", .{failure.path}),
        .read_error => std.fmt.allocPrint(allocator, "rhc: cannot read response file '{s}': {s}", .{ failure.path, failure.detail }),
    };
}

fn expandArgs(
    allocator: Allocator,
    io: Io,
    args: []const []const u8,
    base_dir: []const u8,
    depth: usize,
    stack: *std.ArrayListUnmanaged([]const u8),
    out: *std.ArrayListUnmanaged([]const u8),
    failure: *ExpandFailure,
) ExpandError!void {
    for (args) |arg| {
        if (arg.len > 1 and arg[0] == '@') {
            try expandResponseFile(allocator, io, arg[1..], base_dir, depth, stack, out, failure);
        } else {
            try out.append(allocator, arg);
        }
    }
}

fn expandResponseFile(
    allocator: Allocator,
    io: Io,
    raw_path: []const u8,
    base_dir: []const u8,
    depth: usize,
    stack: *std.ArrayListUnmanaged([]const u8),
    out: *std.ArrayListUnmanaged([]const u8),
    failure: *ExpandFailure,
) ExpandError!void {
    if (depth >= max_response_file_depth) {
        failure.* = .{ .kind = .too_deep, .path = raw_path };
        return error.ExpandFailed;
    }
    const resolved = try std.fs.path.resolve(allocator, &.{ base_dir, raw_path });
    for (stack.items) |open_path| {
        if (std.mem.eql(u8, open_path, resolved)) {
            failure.* = .{ .kind = .cycle, .path = raw_path };
            return error.ExpandFailed;
        }
    }
    const content = Dir.readFileAlloc(.cwd(), io, resolved, allocator, .limited(max_response_file_bytes)) catch |err| {
        failure.* = switch (err) {
            error.FileNotFound => .{ .kind = .file_not_found, .path = raw_path },
            error.StreamTooLong => .{ .kind = .read_error, .path = raw_path, .detail = "file exceeds 10 MiB limit" },
            else => .{ .kind = .read_error, .path = raw_path, .detail = @errorName(err) },
        };
        return error.ExpandFailed;
    };

    var tokens: std.ArrayListUnmanaged([]const u8) = .empty;
    try tokenizeResponse(allocator, content, raw_path, &tokens, failure);

    try stack.append(allocator, resolved);
    defer _ = stack.pop();
    const next_base = std.fs.path.dirname(resolved) orelse ".";
    try expandArgs(allocator, io, tokens.items, next_base, depth + 1, stack, out, failure);
}

fn tokenizeResponse(
    allocator: Allocator,
    content: []const u8,
    path: []const u8,
    tokens: *std.ArrayListUnmanaged([]const u8),
    failure: *ExpandFailure,
) ExpandError!void {
    var i: usize = 0;
    while (i < content.len) {
        while (i < content.len and isResponseWhitespace(content[i])) i += 1;
        if (i >= content.len) break;

        var token: std.ArrayListUnmanaged(u8) = .empty;
        errdefer token.deinit(allocator);

        while (i < content.len) {
            const c = content[i];
            if (isResponseWhitespace(c)) break;
            if (c == '\\') {
                i += 1;
                if (i >= content.len) {
                    failure.* = .{ .kind = .dangling_escape, .path = path };
                    return error.ExpandFailed;
                }
                try token.append(allocator, content[i]);
                i += 1;
            } else if (c == '"' or c == '\'') {
                const quote = c;
                i += 1;
                while (true) {
                    if (i >= content.len) {
                        failure.* = .{ .kind = .unterminated_quote, .path = path };
                        return error.ExpandFailed;
                    }
                    const qc = content[i];
                    if (qc == quote) {
                        i += 1;
                        break;
                    }
                    if (qc == '\\') {
                        i += 1;
                        if (i >= content.len) {
                            failure.* = .{ .kind = .dangling_escape, .path = path };
                            return error.ExpandFailed;
                        }
                        try token.append(allocator, content[i]);
                        i += 1;
                    } else {
                        try token.append(allocator, qc);
                        i += 1;
                    }
                }
            } else {
                try token.append(allocator, c);
                i += 1;
            }
        }
        try tokens.append(allocator, try token.toOwnedSlice(allocator));
    }
}

fn isResponseWhitespace(c: u8) bool {
    return c == ' ' or c == '\t' or c == '\n' or c == '\r' or c == 0x0b or c == 0x0c;
}

// ── Driver argument parsing ─────────────────────────────────────────────────

pub const DriverMode = enum { make, compile_only };

pub const DriverOptLevel = enum { O0, O1, O2 };

pub const Jobs = union(enum) {
    unlimited,
    n: u32,
};

/// Environment inputs that seed the package-database stack (#1050).
/// `RHC_PACKAGE_PATH` is RHC's native spelling and takes precedence over
/// `GHC_PACKAGE_PATH` whenever it is present, including when set to empty.
pub const DriverEnv = struct {
    rhc_package_path: ?[]const u8 = null,
    ghc_package_path: ?[]const u8 = null,
};

/// One entry in GHC's ordered package-database stack, low-to-high precedence
/// (the last entry wins).  The default stack is `[global]`; environment seeding
/// (`RHC_PACKAGE_PATH`, falling back to `GHC_PACKAGE_PATH`) replaces it with
/// specific paths, or appends `[global]` below them for a trailing separator.
/// `-clear-package-db` empties the stack and env metadata;
/// `-global-package-db`, `-user-package-db` and `-package-db <path>` push
/// entries; `-no-user-package-db` / `-no-global-package-db` remove matching
/// entries present at that point.  Duplicates are preserved.
pub const PackageDb = union(enum) {
    global,
    user,
    specific: []const u8,
};

/// The parsed default stack: RHC's implicit global DB and no user DB.
const default_package_db_stack = [_]PackageDb{.{ .global = {} }};

pub const SeededPackageDbs = struct {
    stack: []PackageDb,
    env_paths: []const []const u8,
    env_var: ?[]const u8,
};

/// Split a search-path value with `System.FilePath.splitSearchPath` semantics.
/// POSIX keeps empty components as `"."`; Windows drops empty components and
/// strips paired surrounding double quotes.
pub fn splitSearchPath(allocator: Allocator, value: []const u8, is_windows: bool) error{OutOfMemory}![][]const u8 {
    const separator: u8 = if (is_windows) ';' else ':';
    var components: std.ArrayListUnmanaged([]const u8) = .empty;
    errdefer components.deinit(allocator);

    var start: usize = 0;
    while (true) {
        const end = std.mem.indexOfScalarPos(u8, value, start, separator) orelse value.len;
        const component = value[start..end];
        if (is_windows) {
            // Windows drops empty search-path components.
            if (component.len != 0) {
                if (component.len >= 2 and component[0] == '"' and component[component.len - 1] == '"') {
                    try components.append(allocator, component[1 .. component.len - 1]);
                } else {
                    try components.append(allocator, component);
                }
            }
        } else {
            try components.append(allocator, if (component.len == 0) "." else component);
        }
        if (end == value.len) break;
        start = end + 1;
    }
    return components.toOwnedSlice(allocator);
}

/// Seed the low-to-high package-database stack from the environment, matching
/// GHC's `getUnitDbRefs` (#1050). `RHC_PACKAGE_PATH` wins over
/// `GHC_PACKAGE_PATH` when present (even if empty). A trailing separator
/// appends RHC's default `[GlobalPackageDB]` below the env entries; otherwise
/// the env entries replace the default stack. Returned slices are owned by
/// `allocator` (except the empty `env_paths` when no env var is set).
pub fn seedPackageDbStack(allocator: Allocator, env: DriverEnv) error{OutOfMemory}!SeededPackageDbs {
    return seedPackageDbStackForPlatform(allocator, env, builtin.os.tag == .windows);
}

fn seedPackageDbStackForPlatform(allocator: Allocator, env: DriverEnv, is_windows: bool) error{OutOfMemory}!SeededPackageDbs {
    const Selection = struct {
        value: []const u8,
        var_name: []const u8,
    };
    const selection: ?Selection = if (env.rhc_package_path) |value|
        .{ .value = value, .var_name = "RHC_PACKAGE_PATH" }
    else if (env.ghc_package_path) |value|
        .{ .value = value, .var_name = "GHC_PACKAGE_PATH" }
    else
        null;

    const selected = selection orelse {
        const stack = try allocator.alloc(PackageDb, 1);
        stack[0] = .{ .global = {} };
        return .{ .stack = stack, .env_paths = &.{}, .env_var = null };
    };

    const separator: u8 = if (is_windows) ';' else ':';
    const has_trailing_separator = selected.value.len > 0 and selected.value[selected.value.len - 1] == separator;
    const path_list = if (has_trailing_separator)
        selected.value[0 .. selected.value.len - 1]
    else
        selected.value;
    const env_paths = try splitSearchPath(allocator, path_list, is_windows);
    errdefer allocator.free(env_paths);

    var stack_len = env_paths.len;
    if (has_trailing_separator) stack_len += 1;
    const stack = try allocator.alloc(PackageDb, stack_len);
    errdefer allocator.free(stack);

    var out_idx: usize = 0;
    if (has_trailing_separator) {
        stack[out_idx] = .{ .global = {} };
        out_idx += 1;
    }
    var i = env_paths.len;
    while (i > 0) {
        i -= 1;
        stack[out_idx] = .{ .specific = env_paths[i] };
        out_idx += 1;
    }
    return .{ .stack = stack, .env_paths = env_paths, .env_var = selected.var_name };
}

/// GHC ordered output-directory state (`setOutputDir`). `hie` and `stub` are
/// validated and recorded so later `-outputdir`/specific flags resolve in GHC
/// order, but they remain emission no-ops: RHC produces no `.hie` files
/// (`flagHie = False`) and no FFI stubs yet (FFI bridge tracked in #344;
/// artifact emission tracked in #1071).
pub const OutputDirs = struct {
    object: []const u8 = ".",
    interface: []const u8 = ".",
    hie: []const u8 = ".",
    stub: []const u8 = ".",
};

pub const DriverOptions = struct {
    mode: DriverMode = .make,
    output: ?[]const u8 = null,
    opt_level: DriverOptLevel = .O0,
    package_db_stack: []const PackageDb = &default_package_db_stack,
    env_package_db_paths: []const []const u8 = &.{},
    env_package_db_source: ?[]const u8 = null,
    package_env_clear: bool = false,
    hide_all_packages: bool = false,
    packages: []const []const u8 = &.{},
    package_ids: []const []const u8 = &.{},
    this_unit_id: ?[]const u8 = null,
    building_cabal_package: bool = false, // tracked in: https://github.com/adinapoli/rusholme/issues/1035
    output_dirs: OutputDirs = .{},
    import_paths: []const []const u8 = &.{}, // tracked in: https://github.com/adinapoli/rusholme/issues/1033
    haskell2010: bool = false,
    /// CLI `-X<Name>` extensions collected across the invocation.
    /// `-XHaskell2010` selects the language edition without clearing
    /// explicitly requested extensions (matching GHC).  These are unioned
    /// with each module's source `LANGUAGE` pragmas by the parser (#1033).
    language_extensions: std.EnumSet(ast.LanguageExtension) = std.EnumSet(ast.LanguageExtension).initEmpty(),
    warnings_suppressed: bool = false, // tracked in: https://github.com/adinapoli/rusholme/issues/1035
    warning_flags: []const []const u8 = &.{}, // tracked in: https://github.com/adinapoli/rusholme/issues/1035
    static_linking: bool = false, // tracked in: https://github.com/adinapoli/rusholme/issues/1035
    no_link: bool = false,
    verbosity: ?u8 = null,
    jobs: ?Jobs = null,
    inputs: []const []const u8 = &.{},
};

pub const ParseResult = union(enum) {
    ok: DriverOptions,
    @"error": []const u8,
};

pub fn parseDriverArgs(allocator: Allocator, args: []const []const u8, env: DriverEnv) error{OutOfMemory}!ParseResult {
    var opts = DriverOptions{};

    const seeded = try seedPackageDbStack(allocator, env);
    var import_paths: std.ArrayListUnmanaged([]const u8) = .empty;
    try import_paths.append(allocator, ".");
    var package_db_stack: std.ArrayListUnmanaged(PackageDb) = .fromOwnedSlice(seeded.stack);
    var env_package_db_paths: []const []const u8 = seeded.env_paths;
    var env_package_db_source: ?[]const u8 = seeded.env_var;
    var packages: std.ArrayListUnmanaged([]const u8) = .empty;
    var package_ids: std.ArrayListUnmanaged([]const u8) = .empty;
    var warning_flags: std.ArrayListUnmanaged([]const u8) = .empty;
    var inputs: std.ArrayListUnmanaged([]const u8) = .empty;

    const simple_value_options = [_]struct { flag: []const u8, target: *?[]const u8 }{
        .{ .flag = "-o", .target = &opts.output },
        .{ .flag = "-this-unit-id", .target = &opts.this_unit_id },
    };
    const output_dir_options = [_]struct {
        flag: []const u8,
        field: enum { all, object, interface, hie, stub },
    }{
        .{ .flag = "-outputdir", .field = .all },
        .{ .flag = "-odir", .field = .object },
        .{ .flag = "-hidir", .field = .interface },
        .{ .flag = "-hiedir", .field = .hie },
        .{ .flag = "-stubdir", .field = .stub },
    };

    var saw_make = false;
    var saw_compile_only = false;

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (arg.len == 0) return failDriver(allocator, "rhc: empty argument is not valid", .{});
        if (arg[0] != '-') {
            try inputs.append(allocator, arg);
            continue;
        }

        if (std.mem.eql(u8, arg, "--make")) {
            saw_make = true;
            continue;
        }
        if (std.mem.eql(u8, arg, "-c")) {
            saw_compile_only = true;
            continue;
        }
        if (std.mem.eql(u8, arg, "-O")) {
            opts.opt_level = .O1;
            continue;
        }
        if (std.mem.eql(u8, arg, "-O0")) {
            opts.opt_level = .O0;
            continue;
        }
        if (std.mem.eql(u8, arg, "-O1")) {
            opts.opt_level = .O1;
            continue;
        }
        if (std.mem.eql(u8, arg, "-O2")) {
            opts.opt_level = .O2;
            continue;
        }
        if (std.mem.startsWith(u8, arg, "-O") and arg.len > 1) {
            return failDriver(allocator, "rhc: unsupported optimisation level '{s}': supported levels are -O, -O0, -O1, -O2", .{arg});
        }

        if (std.mem.eql(u8, arg, "-hide-all-packages")) {
            opts.hide_all_packages = true;
            continue;
        }
        if (std.mem.eql(u8, arg, "-fbuilding-cabal-package")) {
            opts.building_cabal_package = true;
            continue;
        }
        if (std.mem.eql(u8, arg, "-clear-package-db")) {
            package_db_stack.clearRetainingCapacity();
            env_package_db_paths = &.{};
            env_package_db_source = null;
            continue;
        }
        if (std.mem.eql(u8, arg, "-global-package-db")) {
            try package_db_stack.append(allocator, .{ .global = {} });
            continue;
        }
        if (std.mem.eql(u8, arg, "-user-package-db")) {
            try package_db_stack.append(allocator, .{ .user = {} });
            continue;
        }
        if (std.mem.eql(u8, arg, "-no-user-package-db")) {
            var write: usize = 0;
            for (package_db_stack.items) |entry| {
                switch (entry) {
                    .user => continue,
                    else => {},
                }
                package_db_stack.items[write] = entry;
                write += 1;
            }
            package_db_stack.items.len = write;
            continue;
        }
        if (std.mem.eql(u8, arg, "-no-global-package-db")) {
            var write: usize = 0;
            for (package_db_stack.items) |entry| {
                switch (entry) {
                    .global => continue,
                    else => {},
                }
                package_db_stack.items[write] = entry;
                write += 1;
            }
            package_db_stack.items.len = write;
            continue;
        }
        if (std.mem.eql(u8, arg, "-w")) {
            opts.warnings_suppressed = true;
            continue;
        }
        if (std.mem.eql(u8, arg, "-static")) {
            opts.static_linking = true;
            continue;
        }
        if (std.mem.eql(u8, arg, "-no-link")) {
            opts.no_link = true;
            continue;
        }
        if (std.mem.eql(u8, arg, "-cpp")) {
            return failDriver(allocator, "rhc: unsupported option '-cpp': CPP preprocessing is not supported (rhc does not run a C preprocessor)", .{});
        }
        if (std.mem.eql(u8, arg, "-XHaskell2010")) {
            // Selecting a language edition does not clear explicitly requested
            // `-X` extensions in GHC, regardless of flag order.
            opts.haskell2010 = true;
            continue;
        }

        if (std.mem.eql(u8, arg, "-i")) {
            import_paths.clearRetainingCapacity();
            continue;
        }
        if (std.mem.startsWith(u8, arg, "-i")) {
            try import_paths.append(allocator, arg[2..]);
            continue;
        }
        // Cabal's GHC renderer emits `-I<dir>` and `-optP<arg>` unconditionally
        // even for Haskell-only packages. GHC ignores them when CPP is
        // disabled; rhc has no C preprocessor, so accept both joined and
        // separate forms as validated inert flags without storing/forwarding.
        switch (try consumeInertPrefixOption(allocator, args, &i, arg, "-I")) {
            .not_matched => {},
            .matched => continue,
            .@"error" => |msg| return .{ .@"error" = msg },
        }
        switch (try consumeInertPrefixOption(allocator, args, &i, arg, "-optP")) {
            .not_matched => {},
            .matched => continue,
            .@"error" => |msg| return .{ .@"error" = msg },
        }

        var matched_output_dir = false;
        for (output_dir_options) |spec| {
            switch (matchValueOption(args, &i, arg, spec.flag)) {
                .not_matched => {},
                .missing => return failDriver(allocator, "rhc: {s} requires an argument", .{spec.flag}),
                .value => |value| {
                    if (value.len == 0) {
                        return failDriver(allocator, "rhc: {s} requires a non-empty argument", .{spec.flag});
                    }
                    switch (spec.field) {
                        .all => opts.output_dirs = .{
                            .object = value,
                            .interface = value,
                            .hie = value,
                            .stub = value,
                        },
                        .object => opts.output_dirs.object = value,
                        .interface => opts.output_dirs.interface = value,
                        .hie => opts.output_dirs.hie = value,
                        .stub => opts.output_dirs.stub = value,
                    }
                    matched_output_dir = true;
                },
            }
        }
        if (matched_output_dir) continue;

        var matched_simple = false;
        for (simple_value_options) |spec| {
            switch (try consumeStringOption(allocator, args, &i, arg, spec.flag, spec.target)) {
                .not_matched => {},
                .matched => matched_simple = true,
                .@"error" => |msg| return .{ .@"error" = msg },
            }
        }
        if (matched_simple) continue;

        switch (matchValueOption(args, &i, arg, "-package-env")) {
            .not_matched => {},
            .missing => return failDriver(allocator, "rhc: -package-env requires an argument", .{}),
            .value => |value| {
                if (!std.mem.eql(u8, value, "-")) {
                    return failDriver(allocator, "rhc: unsupported package environment '{s}': only -package-env=- is supported", .{value});
                }
                opts.package_env_clear = true;
                continue;
            },
        }
        switch (matchValueOption(args, &i, arg, "-package-db")) {
            .not_matched => {},
            .missing => return failDriver(allocator, "rhc: -package-db requires an argument", .{}),
            .value => |value| {
                if (value.len == 0) return failDriver(allocator, "rhc: -package-db requires a non-empty argument", .{});
                try package_db_stack.append(allocator, .{ .specific = value });
                continue;
            },
        }
        switch (matchValueOption(args, &i, arg, "-package-id")) {
            .not_matched => {},
            .missing => return failDriver(allocator, "rhc: -package-id requires an argument", .{}),
            .value => |value| {
                if (value.len == 0) return failDriver(allocator, "rhc: -package-id requires a non-empty argument", .{});
                try package_ids.append(allocator, value);
                continue;
            },
        }
        switch (matchValueOption(args, &i, arg, "-package")) {
            .not_matched => {},
            .missing => return failDriver(allocator, "rhc: -package requires an argument", .{}),
            .value => |value| {
                if (value.len == 0) return failDriver(allocator, "rhc: -package requires a non-empty argument", .{});
                try packages.append(allocator, value);
                continue;
            },
        }

        if (std.mem.startsWith(u8, arg, "-X")) {
            const ext_name = arg[2..];
            if (std.mem.eql(u8, ext_name, "CPP")) {
                return failDriver(allocator, "rhc: unsupported language extension '{s}': CPP preprocessing is not supported (rhc does not run a C preprocessor)", .{arg});
            }
            if (std.meta.stringToEnum(ast.LanguageExtension, ext_name)) |ext| {
                opts.language_extensions.insert(ext);
                continue;
            }
            return failDriver(allocator, "rhc: unsupported language extension '{s}': supported extensions are " ++ supported_extension_flags, .{arg});
        }
        if (std.mem.startsWith(u8, arg, "-Wl")) {
            return failDriver(allocator, "rhc: unsupported codegen-changing flag '{s}': external linker options are not supported", .{arg});
        }
        if (std.mem.startsWith(u8, arg, "-W")) {
            try warning_flags.append(allocator, arg);
            continue;
        }
        if (std.mem.eql(u8, arg, "-v")) {
            opts.verbosity = 1;
            continue;
        }
        if (std.mem.startsWith(u8, arg, "-v")) {
            const verbosity = std.fmt.parseInt(u8, arg[2..], 10) catch {
                return failDriver(allocator, "rhc: unsupported option '{s}'", .{arg});
            };
            opts.verbosity = verbosity;
            continue;
        }
        if (std.mem.eql(u8, arg, "-j")) {
            opts.jobs = .unlimited;
            continue;
        }
        if (std.mem.startsWith(u8, arg, "-j")) {
            const count = std.fmt.parseInt(u32, arg[2..], 10) catch {
                return failDriver(allocator, "rhc: unsupported option '{s}'", .{arg});
            };
            opts.jobs = .{ .n = count };
            continue;
        }

        if (isUnsupportedCodegenFlag(arg)) {
            return failDriver(allocator, "rhc: unsupported codegen-changing flag '{s}': rhc's GHC-compatible driver only supports the native backend", .{arg});
        }
        return failDriver(allocator, "rhc: unsupported option '{s}'", .{arg});
    }

    if (saw_make and saw_compile_only) {
        return failDriver(allocator, "rhc: --make and -c cannot be used together", .{});
    }
    opts.mode = if (saw_compile_only) .compile_only else .make;
    if (opts.output != null and opts.mode == .compile_only) {
        return failDriver(allocator, "rhc: -o cannot be combined with -c (compile-only mode does not link)", .{});
    }
    if (opts.output != null and opts.no_link) {
        return failDriver(allocator, "rhc: -o cannot be combined with -no-link (no executable is produced)", .{});
    }
    if (inputs.items.len == 0) return failDriver(allocator, "rhc: no input files", .{});

    opts.package_db_stack = try package_db_stack.toOwnedSlice(allocator);
    opts.env_package_db_paths = env_package_db_paths;
    opts.env_package_db_source = env_package_db_source;
    opts.packages = try packages.toOwnedSlice(allocator);
    opts.package_ids = try package_ids.toOwnedSlice(allocator);
    opts.import_paths = try import_paths.toOwnedSlice(allocator);
    opts.warning_flags = try warning_flags.toOwnedSlice(allocator);
    opts.inputs = try inputs.toOwnedSlice(allocator);
    return .{ .ok = opts };
}

fn failDriver(allocator: Allocator, comptime fmt: []const u8, args: anytype) error{OutOfMemory}!ParseResult {
    return .{ .@"error" = try std.fmt.allocPrint(allocator, fmt, args) };
}

const ValueMatch = union(enum) {
    not_matched,
    value: []const u8,
    missing,
};

fn matchValueOption(args: []const []const u8, i: *usize, arg: []const u8, flag: []const u8) ValueMatch {
    if (arg.len > flag.len and std.mem.startsWith(u8, arg, flag) and arg[flag.len] == '=') {
        return .{ .value = arg[flag.len + 1 ..] };
    }
    if (std.mem.eql(u8, arg, flag)) {
        if (i.* + 1 >= args.len) return .missing;
        i.* += 1;
        return .{ .value = args[i.*] };
    }
    return .not_matched;
}

const StringOptionOutcome = union(enum) {
    not_matched,
    matched,
    @"error": []const u8,
};

fn consumeStringOption(
    allocator: Allocator,
    args: []const []const u8,
    i: *usize,
    arg: []const u8,
    flag: []const u8,
    target: *?[]const u8,
) error{OutOfMemory}!StringOptionOutcome {
    switch (matchValueOption(args, i, arg, flag)) {
        .not_matched => return .not_matched,
        .missing => return .{ .@"error" = try std.fmt.allocPrint(allocator, "rhc: {s} requires an argument", .{flag}) },
        .value => |value| {
            if (value.len == 0) {
                return .{ .@"error" = try std.fmt.allocPrint(allocator, "rhc: {s} requires a non-empty argument", .{flag}) };
            }
            target.* = value;
            return .matched;
        },
    }
}

/// Consume a validated-but-inert flag that accepts a value either joined to
/// the flag (`-I<dir>`) or as the following argument (`-I <dir>`).
fn consumeInertPrefixOption(
    allocator: Allocator,
    args: []const []const u8,
    i: *usize,
    arg: []const u8,
    flag: []const u8,
) error{OutOfMemory}!StringOptionOutcome {
    if (!std.mem.startsWith(u8, arg, flag)) return .not_matched;
    if (arg.len > flag.len) return .matched;
    if (i.* + 1 >= args.len) {
        return .{ .@"error" = try std.fmt.allocPrint(allocator, "rhc: {s} requires an argument", .{flag}) };
    }
    i.* += 1;
    if (args[i.*].len == 0) {
        return .{ .@"error" = try std.fmt.allocPrint(allocator, "rhc: {s} requires a non-empty argument", .{flag}) };
    }
    return .matched;
}

// ── Package-database resolution ─────────────────────────────────────────────

pub const ResolvePackageDbResult = union(enum) {
    ok: [][]const u8,
    @"error": []const u8,
};

const missing_user_package_db_message = "rhc: cannot resolve user package database: HOME is not set";

/// Resolve the ordered package-DB stack into the search-path list consumed by
/// `compile_env`: highest-precedence entry first, matching GHC's later-DB
/// shadows-earlier-DB semantics and `tryLoadFromPackageDbs`'s first-match
/// search.
///
/// `.global` resolves to `global_package_db` (the boot-store root reported by
/// `--print-global-package-db`).  `.specific` resolves to its path.  `.user`
/// resolves to `user_package_db`, which the caller computes from the user
/// store root (`~/.rhc/store/<arch>-<os>-<version>`); a missing value yields
/// a structured diagnostic with static storage.
pub fn resolvePackageDbSearchPaths(
    allocator: Allocator,
    package_db_stack: []const PackageDb,
    global_package_db: []const u8,
    user_package_db: ?[]const u8,
) error{OutOfMemory}!ResolvePackageDbResult {
    var search_paths: std.ArrayListUnmanaged([]const u8) = .empty;
    errdefer search_paths.deinit(allocator);
    var i = package_db_stack.len;
    while (i > 0) {
        i -= 1;
        switch (package_db_stack[i]) {
            .global => try search_paths.append(allocator, global_package_db),
            .specific => |path| try search_paths.append(allocator, path),
            .user => {
                const path = user_package_db orelse {
                    search_paths.deinit(allocator);
                    return .{ .@"error" = missing_user_package_db_message };
                };
                try search_paths.append(allocator, path);
            },
        }
    }
    return .{ .ok = try search_paths.toOwnedSlice(allocator) };
}

fn isUnsupportedCodegenFlag(arg: []const u8) bool {
    // Broad `-f` classification: tighten when enforcing warning/format flags
    // (tracked in: https://github.com/adinapoli/rusholme/issues/1035).
    const prefixes = [_][]const u8{
        "-f",
        "-optc",
        "-optl",
        "-opta",
        "-optF",
        "-optL",
        "-dynamic",
        "-prof",
        "-threaded",
        "-pgm",
        "-l",
        "-L",
        "-rtsopts",
        "-with-rtsopts",
        "-split-sections",
        "-no-hs-main",
    };
    for (prefixes) |prefix| {
        if (std.mem.startsWith(u8, arg, prefix)) return true;
    }
    return false;
}

// ── Input resolution ────────────────────────────────────────────────────────

pub const ResolveResult = union(enum) {
    ok: [][]const u8,
    @"error": []const u8,
};

pub fn resolveInputs(allocator: Allocator, io: Io, opts: *const DriverOptions) error{OutOfMemory}!ResolveResult {
    var resolved: std.ArrayListUnmanaged([]const u8) = .empty;
    for (opts.inputs) |raw| {
        if (foreignInputKind(raw)) |kind| {
            return .{ .@"error" = try std.fmt.allocPrint(
                allocator,
                "rhc: unsupported {s} input '{s}': only Haskell source files (.hs) are supported ({s})",
                .{ kind.label(), raw, kind.reason() },
            ) };
        }
        if (isExplicitFilePath(raw)) {
            if (!pathExists(io, raw)) {
                return .{ .@"error" = try std.fmt.allocPrint(allocator, "rhc: file not found: {s}", .{raw}) };
            }
            try resolved.append(allocator, raw);
            continue;
        }
        const module_rel = try moduleRelPath(allocator, raw);
        var found: ?[]const u8 = null;
        for (opts.import_paths) |dir| {
            const candidate = if (dir.len == 0 or std.mem.eql(u8, dir, "."))
                try allocator.dupe(u8, module_rel)
            else
                try std.fs.path.join(allocator, &.{ dir, module_rel });
            if (pathExists(io, candidate)) {
                found = candidate;
                break;
            }
            allocator.free(candidate);
        }
        if (found) |path| {
            try resolved.append(allocator, path);
        } else {
            return .{ .@"error" = try std.fmt.allocPrint(allocator, "rhc: cannot find module '{s}' (searched for '{s}' in the import path)", .{ raw, module_rel }) };
        }
    }
    return .{ .ok = try resolved.toOwnedSlice(allocator) };
}

const ForeignInputKind = enum {
    c_cpp,
    assembly,
    object,
    archive_or_shared_library,
    cmm,

    fn label(self: ForeignInputKind) []const u8 {
        return switch (self) {
            .c_cpp => "C/C++ source",
            .assembly => "assembly source",
            .object => "object file",
            .archive_or_shared_library => "archive/shared library",
            .cmm => "Cmm source",
        };
    }

    fn reason(self: ForeignInputKind) []const u8 {
        return switch (self) {
            .c_cpp => "rhc does not compile C/C++ code",
            .assembly => "rhc does not assemble",
            .object => "rhc does not link object files",
            .archive_or_shared_library => "rhc does not link archives or shared libraries",
            .cmm => "rhc does not compile Cmm code",
        };
    }
};

/// Classify foreign source/toolchain inputs by their precise suffix before
/// path-existence checks, so C/C++/asm/object/archive/Cmm inputs fail with a
/// kind-specific diagnostic rather than a generic missing-file error.
fn foreignInputKind(path: []const u8) ?ForeignInputKind {
    const Suffix = struct {
        suffix: []const u8,
        kind: ForeignInputKind,
    };
    const suffixes = [_]Suffix{
        .{ .suffix = ".c", .kind = .c_cpp },
        .{ .suffix = ".cc", .kind = .c_cpp },
        .{ .suffix = ".cp", .kind = .c_cpp },
        .{ .suffix = ".cpp", .kind = .c_cpp },
        .{ .suffix = ".cxx", .kind = .c_cpp },
        .{ .suffix = ".c++", .kind = .c_cpp },
        .{ .suffix = ".C", .kind = .c_cpp },
        .{ .suffix = ".m", .kind = .c_cpp },
        .{ .suffix = ".mm", .kind = .c_cpp },
        .{ .suffix = ".s", .kind = .assembly },
        .{ .suffix = ".S", .kind = .assembly },
        .{ .suffix = ".asm", .kind = .assembly },
        .{ .suffix = ".o", .kind = .object },
        .{ .suffix = ".obj", .kind = .object },
        .{ .suffix = ".a", .kind = .archive_or_shared_library },
        .{ .suffix = ".so", .kind = .archive_or_shared_library },
        .{ .suffix = ".dylib", .kind = .archive_or_shared_library },
        .{ .suffix = ".dll", .kind = .archive_or_shared_library },
        .{ .suffix = ".lib", .kind = .archive_or_shared_library },
        .{ .suffix = ".cmm", .kind = .cmm },
    };
    for (suffixes) |entry| {
        if (std.mem.endsWith(u8, path, entry.suffix)) return entry.kind;
    }
    return null;
}

fn isExplicitFilePath(raw: []const u8) bool {
    if (std.mem.indexOfScalar(u8, raw, '/') != null) return true;
    if (std.mem.indexOfScalar(u8, raw, '\\') != null) return true;
    return std.mem.endsWith(u8, raw, ".hs") or std.mem.endsWith(u8, raw, ".lhs");
}

fn moduleRelPath(allocator: Allocator, module_name: []const u8) error{OutOfMemory}![]u8 {
    const out = try allocator.alloc(u8, module_name.len + 3);
    for (module_name, 0..) |c, idx| {
        out[idx] = if (c == '.') '/' else c;
    }
    @memcpy(out[module_name.len..], ".hs");
    return out;
}

fn pathExists(io: Io, path: []const u8) bool {
    Dir.access(.cwd(), io, path, .{}) catch return false;
    return true;
}

// ── Test helpers ────────────────────────────────────────────────────────────

fn testTmpDirPath(allocator: Allocator, tmp: *std.testing.TmpDir) ![]const u8 {
    const path_z = try Dir.realPathFileAlloc(tmp.dir, testing.io, ".", allocator);
    defer allocator.free(path_z);
    return allocator.dupe(u8, path_z);
}

fn expectStringsEqual(expected: []const []const u8, actual: []const []const u8) !void {
    try testing.expectEqual(expected.len, actual.len);
    for (expected, actual) |exp, got| {
        try testing.expectEqualStrings(exp, got);
    }
}

fn expectPackageDbStack(expected: []const PackageDb, actual: []const PackageDb) !void {
    try testing.expectEqual(expected.len, actual.len);
    for (expected, actual) |exp, got| {
        try testing.expectEqual(std.meta.activeTag(exp), std.meta.activeTag(got));
        switch (exp) {
            .specific => |exp_path| try testing.expectEqualStrings(exp_path, got.specific),
            .global, .user => {},
        }
    }
}

fn expectExpandError(allocator: Allocator, io: Io, args: []const []const u8, needles: []const []const u8) !void {
    switch (try expandResponseFiles(allocator, io, args)) {
        .ok => {
            std.debug.print("expected response-file expansion error for {any}\n", .{args});
            return error.TestUnexpectedResult;
        },
        .@"error" => |msg| {
            for (needles) |needle| {
                if (std.mem.indexOf(u8, msg, needle) == null) {
                    std.debug.print("expansion error '{s}' does not contain '{s}'\n", .{ msg, needle });
                    return error.TestUnexpectedResult;
                }
            }
        },
    }
}

fn expectParseOkWithEnv(allocator: Allocator, args: []const []const u8, env: DriverEnv) !DriverOptions {
    switch (try parseDriverArgs(allocator, args, env)) {
        .ok => |opts| return opts,
        .@"error" => |msg| {
            std.debug.print("unexpected parse error for {any}: {s}\n", .{ args, msg });
            return error.TestUnexpectedResult;
        },
    }
}

fn expectParseOk(allocator: Allocator, args: []const []const u8) !DriverOptions {
    return expectParseOkWithEnv(allocator, args, .{});
}

fn expectParseError(allocator: Allocator, args: []const []const u8, needles: []const []const u8) !void {
    switch (try parseDriverArgs(allocator, args, .{})) {
        .ok => {
            std.debug.print("expected parse error for {any}\n", .{args});
            return error.TestUnexpectedResult;
        },
        .@"error" => |msg| {
            for (needles) |needle| {
                if (std.mem.indexOf(u8, msg, needle) == null) {
                    std.debug.print("parse error for {any} = '{s}', expected to contain '{s}'\n", .{ args, msg, needle });
                    return error.TestUnexpectedResult;
                }
            }
        },
    }
}

fn expectResolveError(allocator: Allocator, io: Io, opts: *const DriverOptions, needles: []const []const u8) !void {
    switch (try resolveInputs(allocator, io, opts)) {
        .ok => {
            std.debug.print("expected resolve error for inputs {any}\n", .{opts.inputs});
            return error.TestUnexpectedResult;
        },
        .@"error" => |msg| {
            for (needles) |needle| {
                if (std.mem.indexOf(u8, msg, needle) == null) {
                    std.debug.print("resolve error '{s}' does not contain '{s}'\n", .{ msg, needle });
                    return error.TestUnexpectedResult;
                }
            }
        },
    }
}

fn freeSeededPackageDbs(allocator: Allocator, seeded: SeededPackageDbs) void {
    allocator.free(seeded.stack);
    allocator.free(seeded.env_paths);
}

fn expectQueryOutput(allocator: Allocator, args: []const []const u8, ctx: QueryContext, expected: []const u8) !void {
    const outcome = (try handleQuery(allocator, args, ctx)) orelse {
        std.debug.print("expected query outcome for {any}\n", .{args});
        return error.TestUnexpectedResult;
    };
    switch (outcome) {
        .output => |text| try testing.expectEqualStrings(expected, text),
        .@"error" => |msg| {
            std.debug.print("unexpected query error for {any}: {s}\n", .{ args, msg });
            return error.TestUnexpectedResult;
        },
    }
}

fn expectQueryError(allocator: Allocator, args: []const []const u8, ctx: QueryContext, needles: []const []const u8) !void {
    const outcome = (try handleQuery(allocator, args, ctx)) orelse {
        std.debug.print("expected query error outcome for {any}\n", .{args});
        return error.TestUnexpectedResult;
    };
    switch (outcome) {
        .output => {
            std.debug.print("expected query error for {any}\n", .{args});
            return error.TestUnexpectedResult;
        },
        .@"error" => |msg| {
            for (needles) |needle| {
                if (std.mem.indexOf(u8, msg, needle) == null) {
                    std.debug.print("query error '{s}' does not contain '{s}'\n", .{ msg, needle });
                    return error.TestUnexpectedResult;
                }
            }
        },
    }
}

// ── Unit tests ──────────────────────────────────────────────────────────────

test "ghc_compat: expandResponseFiles tokenizes quotes, escapes and nested files" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try testTmpDirPath(alloc, &tmp);

    try tmp.dir.writeFile(io, .{
        .sub_path = "inner.rsp",
        .data = "-O2 \"last arg\"\n",
    });
    try tmp.dir.writeFile(io, .{
        .sub_path = "outer.rsp",
        .data = "-package-env=-\n--make \"two words\" 'single quoted' back\\ slash mid\"token\"\n@inner.rsp\n",
    });
    const outer = try std.fs.path.join(alloc, &.{ dir, "outer.rsp" });
    const outer_arg = try std.fmt.allocPrint(alloc, "@{s}", .{outer});

    const result = try expandResponseFiles(alloc, io, &.{ "@", "-optP@x", outer_arg });
    switch (result) {
        .@"error" => |msg| {
            std.debug.print("unexpected expansion error: {s}\n", .{msg});
            return error.TestUnexpectedResult;
        },
        .ok => |tokens| {
            const expected = [_][]const u8{
                "@",
                "-optP@x",
                "-package-env=-",
                "--make",
                "two words",
                "single quoted",
                "back slash",
                "midtoken",
                "-O2",
                "last arg",
            };
            try testing.expectEqual(expected.len, tokens.len);
            for (expected, tokens) |exp, got| {
                try testing.expectEqualStrings(exp, got);
            }
        },
    }
}

test "ghc_compat: expandResponseFiles reports missing, cycle, depth, quote and escape errors" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try testTmpDirPath(alloc, &tmp);

    const missing = try std.fmt.allocPrint(alloc, "@{s}/missing.rsp", .{dir});
    try expectExpandError(alloc, io, &.{missing}, &.{ "not found", "missing.rsp" });

    try tmp.dir.writeFile(io, .{ .sub_path = "cycle.rsp", .data = "@cycle.rsp\n" });
    const cycle = try std.fmt.allocPrint(alloc, "@{s}/cycle.rsp", .{dir});
    try expectExpandError(alloc, io, &.{cycle}, &.{ "cycle", "cycle.rsp" });

    const depth_files = max_response_file_depth + 2;
    var i: usize = 0;
    while (i < depth_files) : (i += 1) {
        const name = try std.fmt.allocPrint(alloc, "d{d}.rsp", .{i});
        const content = if (i + 1 == depth_files)
            "--make\n"
        else
            try std.fmt.allocPrint(alloc, "@d{d}.rsp\n", .{i + 1});
        try tmp.dir.writeFile(io, .{ .sub_path = name, .data = content });
    }
    const depth_arg = try std.fmt.allocPrint(alloc, "@{s}/d0.rsp", .{dir});
    const depth_leaf = try std.fmt.allocPrint(alloc, "d{d}.rsp", .{max_response_file_depth});
    try expectExpandError(alloc, io, &.{depth_arg}, &.{ "nested too deeply", depth_leaf });

    try tmp.dir.writeFile(io, .{ .sub_path = "quote.rsp", .data = "--make \"oops\n" });
    const quote_arg = try std.fmt.allocPrint(alloc, "@{s}/quote.rsp", .{dir});
    try expectExpandError(alloc, io, &.{quote_arg}, &.{ "unterminated quote", "quote.rsp" });

    try tmp.dir.writeFile(io, .{ .sub_path = "escape.rsp", .data = "--make foo\\" });
    const escape_arg = try std.fmt.allocPrint(alloc, "@{s}/escape.rsp", .{dir});
    try expectExpandError(alloc, io, &.{escape_arg}, &.{ "trailing backslash", "escape.rsp" });
}

test "ghc_compat: parseDriverArgs accepts Cabal --make invocation" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const args = [_][]const u8{
        "-package-env=-",
        "--make",
        "-no-link",
        "-fbuilding-cabal-package",
        "-O",
        "-static",
        "-outputdir",
        "dist/build",
        "-odir",
        "dist/o",
        "-hidir",
        "dist/hi",
        "-hiedir",
        "dist/hie",
        "-stubdir",
        "dist/stub",
        "-i",
        "-iapp",
        "-i.",
        "-Idist/include",
        "-optP-include",
        "-optPdist/ghc-options",
        "-this-unit-id",
        "main-1.0",
        "-hide-all-packages",
        "-Wmissing-home-modules",
        "-no-user-package-db",
        "-package-db",
        "dist/pkgdb",
        "-package-id",
        "base-4.0",
        "-package=bytestring",
        "-XHaskell2010",
        "app/Main.hs",
        "Helper",
        "-v0",
        "-j4",
        "-w",
    };
    const opts = try expectParseOk(alloc, &args);

    try testing.expectEqual(DriverMode.make, opts.mode);
    try testing.expect(opts.no_link);
    try testing.expect(opts.building_cabal_package);
    try testing.expectEqual(DriverOptLevel.O1, opts.opt_level);
    try testing.expect(opts.static_linking);
    try testing.expectEqualStrings("dist/o", opts.output_dirs.object);
    try testing.expectEqualStrings("dist/hi", opts.output_dirs.interface);
    try testing.expectEqualStrings("dist/hie", opts.output_dirs.hie);
    try testing.expectEqualStrings("dist/stub", opts.output_dirs.stub);
    try expectStringsEqual(&.{ "app", "." }, opts.import_paths);
    try testing.expectEqualStrings("main-1.0", opts.this_unit_id.?);
    try testing.expect(opts.hide_all_packages);
    try expectStringsEqual(&.{"-Wmissing-home-modules"}, opts.warning_flags);
    const expected_stack = [_]PackageDb{
        .{ .global = {} },
        .{ .specific = "dist/pkgdb" },
    };
    try expectPackageDbStack(&expected_stack, opts.package_db_stack);
    try expectStringsEqual(&.{"base-4.0"}, opts.package_ids);
    try expectStringsEqual(&.{"bytestring"}, opts.packages);
    try testing.expect(opts.haskell2010);
    try testing.expectEqual(@as(usize, 0), opts.language_extensions.count());
    try testing.expect(opts.package_env_clear);
    try testing.expectEqual(@as(?u8, 0), opts.verbosity);
    try testing.expectEqual(Jobs{ .n = 4 }, opts.jobs.?);
    try testing.expect(opts.warnings_suppressed);
    try expectStringsEqual(&.{ "app/Main.hs", "Helper" }, opts.inputs);
}

test "ghc_compat: parseDriverArgs rejects CPP activation explicitly" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const flags = [_][]const u8{ "-cpp", "-XCPP" };
    for (flags) |flag| {
        try expectParseError(alloc, &.{ flag, "Main.hs" }, &.{
            flag,
            "CPP preprocessing is not supported",
            "rhc does not run a C preprocessor",
        });
        try expectParseError(alloc, &.{ "Main.hs", flag }, &.{
            flag,
            "CPP preprocessing is not supported",
            "rhc does not run a C preprocessor",
        });
    }

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const io = testing.io;
    const dir = try testTmpDirPath(alloc, &tmp);

    const rsp_cases = [_]struct { name: []const u8, data: []const u8, flag: []const u8 }{
        .{ .name = "cpp.rsp", .data = "--make\nMain.hs\n-cpp\n", .flag = "-cpp" },
        .{ .name = "xcpp.rsp", .data = "-XCPP\n--make\nMain.hs\n", .flag = "-XCPP" },
    };
    for (rsp_cases) |case| {
        try tmp.dir.writeFile(io, .{ .sub_path = case.name, .data = case.data });
        const rsp_arg = try std.fmt.allocPrint(alloc, "@{s}/{s}", .{ dir, case.name });
        const expanded = try expandResponseFiles(alloc, io, &.{rsp_arg});
        const expanded_args = switch (expanded) {
            .ok => |args| args,
            .@"error" => |msg| {
                std.debug.print("unexpected response-file expansion error: {s}\n", .{msg});
                return error.TestUnexpectedResult;
            },
        };
        switch (try parseDriverArgs(alloc, expanded_args, .{})) {
            .ok => {
                std.debug.print("expected CPP response-file parse error for {s}\n", .{case.name});
                return error.TestUnexpectedResult;
            },
            .@"error" => |msg| {
                try testing.expect(std.mem.indexOf(u8, msg, case.flag) != null);
                try testing.expect(std.mem.indexOf(u8, msg, "CPP preprocessing is not supported") != null);
                try testing.expect(std.mem.indexOf(u8, msg, "rhc does not run a C preprocessor") != null);
            },
        }
    }
}

test "ghc_compat: parseDriverArgs accepts -I and -optP as inert compatibility flags" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    // DriverOptions must not retain preprocessor/include state: Cabal emits
    // these flags unconditionally even when CPP is disabled.
    try testing.expect(!@hasField(DriverOptions, "include_dirs"));
    try testing.expect(!@hasField(DriverOptions, "opt_p"));

    const opts = try expectParseOk(alloc, &.{
        "-I",
        "dist/include",
        "-Iattached/include",
        "-optP",
        "-include",
        "-optPattached/ghc-options",
        "Main.hs",
    });
    try expectStringsEqual(&.{"Main.hs"}, opts.inputs);
    try expectStringsEqual(&.{"."}, opts.import_paths);
    try testing.expect(opts.output == null);
    try testing.expectEqual(@as(usize, 0), opts.language_extensions.count());

    try expectParseError(alloc, &.{ "Main.hs", "-I" }, &.{"-I requires an argument"});
    try expectParseError(alloc, &.{ "Main.hs", "-I", "" }, &.{"-I requires a non-empty argument"});
    try expectParseError(alloc, &.{ "Main.hs", "-optP" }, &.{"-optP requires an argument"});
    try expectParseError(alloc, &.{ "Main.hs", "-optP", "" }, &.{"-optP requires a non-empty argument"});
}

test "ghc_compat: parseDriverArgs handles -c, -o and optimisation levels" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const default_opts = try expectParseOk(alloc, &.{"Main.hs"});
    try testing.expectEqual(DriverMode.make, default_opts.mode);
    try testing.expectEqual(DriverOptLevel.O0, default_opts.opt_level);
    try testing.expect(default_opts.output == null);
    try expectStringsEqual(&.{"."}, default_opts.import_paths);

    const compile_opts = try expectParseOk(alloc, &.{ "-c", "Main.hs", "-outputdir", "out", "-O2" });
    try testing.expectEqual(DriverMode.compile_only, compile_opts.mode);
    try testing.expectEqual(DriverOptLevel.O2, compile_opts.opt_level);
    try testing.expectEqualStrings("out", compile_opts.output_dirs.object);
    try testing.expectEqualStrings("out", compile_opts.output_dirs.interface);
    try testing.expectEqualStrings("out", compile_opts.output_dirs.hie);
    try testing.expectEqualStrings("out", compile_opts.output_dirs.stub);
    try testing.expect(compile_opts.output == null);

    const link_opts = try expectParseOk(alloc, &.{ "Main.hs", "-o", "app", "-O" });
    try testing.expectEqual(DriverMode.make, link_opts.mode);
    try testing.expectEqual(DriverOptLevel.O1, link_opts.opt_level);
    try testing.expectEqualStrings("app", link_opts.output.?);

    const o0_opts = try expectParseOk(alloc, &.{ "-O0", "Main.hs" });
    try testing.expectEqual(DriverOptLevel.O0, o0_opts.opt_level);

    const jobs_unlimited = try expectParseOk(alloc, &.{ "-j", "Main.hs" });
    try testing.expectEqual(Jobs.unlimited, jobs_unlimited.jobs.?);

    try expectParseError(alloc, &.{ "-O3", "Main.hs" }, &.{"unsupported optimisation level"});
    try expectParseError(alloc, &.{ "-Os", "Main.hs" }, &.{"unsupported optimisation level"});
    try expectParseError(alloc, &.{ "-Oz", "Main.hs" }, &.{"unsupported optimisation level"});
    try expectParseError(alloc, &.{ "-c", "-o", "x", "Main.hs" }, &.{ "-o", "-c" });
    try expectParseError(alloc, &.{ "-no-link", "-o", "x", "Main.hs" }, &.{ "-o", "-no-link" });
    try expectParseError(alloc, &.{ "--make", "-c", "Main.hs" }, &.{ "--make", "-c" });
    try expectParseError(alloc, &.{ "Main.hs", "-o" }, &.{"-o requires an argument"});
    try expectParseError(alloc, &.{"-c"}, &.{"no input files"});
}

test "ghc_compat: parseDriverArgs applies ordered output directory semantics" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const default_opts = try expectParseOk(alloc, &.{"Main.hs"});
    try testing.expectEqualStrings(".", default_opts.output_dirs.object);
    try testing.expectEqualStrings(".", default_opts.output_dirs.interface);
    try testing.expectEqualStrings(".", default_opts.output_dirs.hie);
    try testing.expectEqualStrings(".", default_opts.output_dirs.stub);

    const distinct = try expectParseOk(alloc, &.{
        "-outputdir", "out",
        "-odir",      "obj",
        "-hidir",     "hi",
        "-hiedir",    "hie",
        "-stubdir",   "stub",
        "-c",         "Main.hs",
    });
    try testing.expectEqualStrings("obj", distinct.output_dirs.object);
    try testing.expectEqualStrings("hi", distinct.output_dirs.interface);
    try testing.expectEqualStrings("hie", distinct.output_dirs.hie);
    try testing.expectEqualStrings("stub", distinct.output_dirs.stub);

    // `-hiedir`/`-stubdir` are recorded in order without affecting the
    // object/interface directories that RHC actually emits into.
    const noop_dirs = try expectParseOk(alloc, &.{
        "-outputdir", "out",
        "-hiedir",    "ignored-hie",
        "-stubdir",   "ignored-stub",
        "Main.hs",
    });
    try testing.expectEqualStrings("out", noop_dirs.output_dirs.object);
    try testing.expectEqualStrings("out", noop_dirs.output_dirs.interface);
    try testing.expectEqualStrings("ignored-hie", noop_dirs.output_dirs.hie);
    try testing.expectEqualStrings("ignored-stub", noop_dirs.output_dirs.stub);

    // A later `-outputdir` overrides earlier specific flags.
    const output_last = try expectParseOk(alloc, &.{
        "-odir",      "x",
        "-hidir",     "h",
        "-outputdir", "y",
        "Main.hs",
    });
    try testing.expectEqualStrings("y", output_last.output_dirs.object);
    try testing.expectEqualStrings("y", output_last.output_dirs.interface);
    try testing.expectEqualStrings("y", output_last.output_dirs.hie);
    try testing.expectEqualStrings("y", output_last.output_dirs.stub);

    // Later specific flags override only their own directory.
    const output_first = try expectParseOk(alloc, &.{
        "-outputdir", "y",
        "-odir",      "x",
        "-hidir",     "h",
        "Main.hs",
    });
    try testing.expectEqualStrings("x", output_first.output_dirs.object);
    try testing.expectEqualStrings("h", output_first.output_dirs.interface);
    try testing.expectEqualStrings("y", output_first.output_dirs.hie);
    try testing.expectEqualStrings("y", output_first.output_dirs.stub);

    const equals_form = try expectParseOk(alloc, &.{ "-outputdir=eq", "-stubdir=eqstub", "Main.hs" });
    try testing.expectEqualStrings("eq", equals_form.output_dirs.object);
    try testing.expectEqualStrings("eq", equals_form.output_dirs.interface);
    try testing.expectEqualStrings("eq", equals_form.output_dirs.hie);
    try testing.expectEqualStrings("eqstub", equals_form.output_dirs.stub);

    for ([_][]const u8{ "-outputdir", "-odir", "-hidir", "-hiedir", "-stubdir" }) |flag| {
        try expectParseError(alloc, &.{ "Main.hs", flag }, &.{ flag, "requires an argument" });
        try expectParseError(alloc, &.{ "Main.hs", flag, "" }, &.{ flag, "requires a non-empty argument" });
    }
}

test "ghc_compat: parseDriverArgs handles -i reset semantics" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const default_opts = try expectParseOk(alloc, &.{"Main.hs"});
    try expectStringsEqual(&.{"."}, default_opts.import_paths);

    const appended = try expectParseOk(alloc, &.{ "-ia", "Main.hs" });
    try expectStringsEqual(&.{ ".", "a" }, appended.import_paths);

    const reset = try expectParseOk(alloc, &.{ "-ia", "-i", "-ib", "-ic", "Main.hs" });
    try expectStringsEqual(&.{ "b", "c" }, reset.import_paths);

    const cleared = try expectParseOk(alloc, &.{ "-i", "Main.hs" });
    try testing.expectEqual(@as(usize, 0), cleared.import_paths.len);
}

test "ghc_compat: parseDriverArgs handles package-db stack flags sequentially" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const default_opts = try expectParseOk(alloc, &.{"Main.hs"});
    const default_expected = [_]PackageDb{.{ .global = {} }};
    try expectPackageDbStack(&default_expected, default_opts.package_db_stack);

    const cabal_opts = try expectParseOk(alloc, &.{
        "-no-user-package-db",
        "-package-db",
        "a",
        "-package-db",
        "b",
        "Main.hs",
    });
    const cabal_expected = [_]PackageDb{
        .{ .global = {} },
        .{ .specific = "a" },
        .{ .specific = "b" },
    };
    try expectPackageDbStack(&cabal_expected, cabal_opts.package_db_stack);

    const cleared = try expectParseOk(alloc, &.{ "-clear-package-db", "Main.hs" });
    try expectPackageDbStack(&.{}, cleared.package_db_stack);

    const ordered = try expectParseOk(alloc, &.{
        "-clear-package-db",
        "-user-package-db",
        "-package-db",
        "a",
        "-global-package-db",
        "-package-db=b",
        "Main.hs",
    });
    const ordered_expected = [_]PackageDb{
        .{ .user = {} },
        .{ .specific = "a" },
        .{ .global = {} },
        .{ .specific = "b" },
    };
    try expectPackageDbStack(&ordered_expected, ordered.package_db_stack);

    const cleared_after_adds = try expectParseOk(alloc, &.{
        "-package-db",
        "old",
        "-clear-package-db",
        "-package-db",
        "new",
        "Main.hs",
    });
    const cleared_after_expected = [_]PackageDb{.{ .specific = "new" }};
    try expectPackageDbStack(&cleared_after_expected, cleared_after_adds.package_db_stack);

    const user_removed = try expectParseOk(alloc, &.{
        "-user-package-db",
        "-no-user-package-db",
        "Main.hs",
    });
    const default_after_user_removed = [_]PackageDb{.{ .global = {} }};
    try expectPackageDbStack(&default_after_user_removed, user_removed.package_db_stack);

    const user_readded = try expectParseOk(alloc, &.{
        "-no-user-package-db",
        "-user-package-db",
        "Main.hs",
    });
    const readded_expected = [_]PackageDb{
        .{ .global = {} },
        .{ .user = {} },
    };
    try expectPackageDbStack(&readded_expected, user_readded.package_db_stack);

    const user_compacted = try expectParseOk(alloc, &.{
        "-clear-package-db",
        "-user-package-db",
        "-user-package-db",
        "-no-user-package-db",
        "-user-package-db",
        "Main.hs",
    });
    const compacted_expected = [_]PackageDb{.{ .user = {} }};
    try expectPackageDbStack(&compacted_expected, user_compacted.package_db_stack);

    const duplicates = try expectParseOk(alloc, &.{
        "-clear-package-db",
        "-package-db",
        "a",
        "-package-db",
        "a",
        "-global-package-db",
        "-global-package-db",
        "Main.hs",
    });
    const duplicates_expected = [_]PackageDb{
        .{ .specific = "a" },
        .{ .specific = "a" },
        .{ .global = {} },
        .{ .global = {} },
    };
    try expectPackageDbStack(&duplicates_expected, duplicates.package_db_stack);

    try expectParseError(alloc, &.{ "Main.hs", "-package-db" }, &.{"-package-db requires an argument"});
    try expectParseError(alloc, &.{ "Main.hs", "-package-db", "" }, &.{"-package-db requires a non-empty argument"});
}

test "ghc_compat: splitSearchPath matches POSIX PATH semantics" {
    const cases = [_]struct { value: []const u8, expected: []const []const u8 }{
        .{ .value = "", .expected = &.{"."} },
        .{ .value = "a", .expected = &.{"a"} },
        .{ .value = "a:b", .expected = &.{ "a", "b" } },
        .{ .value = "a::b", .expected = &.{ "a", ".", "b" } },
        .{ .value = "a:", .expected = &.{ "a", "." } },
        .{ .value = ":", .expected = &.{ ".", "." } },
        .{ .value = "/foo/bar:/baz", .expected = &.{ "/foo/bar", "/baz" } },
    };
    for (cases) |case| {
        const paths = try splitSearchPath(testing.allocator, case.value, false);
        defer testing.allocator.free(paths);
        try expectStringsEqual(case.expected, paths);
    }
}

test "ghc_compat: splitSearchPath matches Windows search-path semantics" {
    const cases = [_]struct { value: []const u8, expected: []const []const u8 }{
        .{ .value = "", .expected = &.{} },
        .{ .value = ";", .expected = &.{} },
        .{ .value = "a;", .expected = &.{"a"} },
        .{ .value = "a;b", .expected = &.{ "a", "b" } },
        .{ .value = "a;;b", .expected = &.{ "a", "b" } },
        .{ .value = "a;\"b\";c", .expected = &.{ "a", "b", "c" } },
        .{ .value = "\"C:\\Program Files\\GHC\";x", .expected = &.{ "C:\\Program Files\\GHC", "x" } },
    };
    for (cases) |case| {
        const paths = try splitSearchPath(testing.allocator, case.value, true);
        defer testing.allocator.free(paths);
        try expectStringsEqual(case.expected, paths);
    }
}

test "ghc_compat: seedPackageDbStack follows env precedence, ordering and trailing separators" {
    const allocator = testing.allocator;

    {
        const seeded = try seedPackageDbStack(allocator, .{});
        defer freeSeededPackageDbs(allocator, seeded);
        const expected_stack = [_]PackageDb{.{ .global = {} }};
        try expectPackageDbStack(&expected_stack, seeded.stack);
        try testing.expectEqual(@as(usize, 0), seeded.env_paths.len);
        try testing.expect(seeded.env_var == null);
    }

    {
        const seeded = try seedPackageDbStack(allocator, .{ .ghc_package_path = "db" });
        defer freeSeededPackageDbs(allocator, seeded);
        const expected_stack = [_]PackageDb{.{ .specific = "db" }};
        try expectPackageDbStack(&expected_stack, seeded.stack);
        try expectStringsEqual(&.{"db"}, seeded.env_paths);
        try testing.expectEqualStrings("GHC_PACKAGE_PATH", seeded.env_var.?);
    }

    {
        const seeded = try seedPackageDbStackForPlatform(allocator, .{ .rhc_package_path = "db1:db2" }, false);
        defer freeSeededPackageDbs(allocator, seeded);
        const expected_stack = [_]PackageDb{
            .{ .specific = "db2" },
            .{ .specific = "db1" },
        };
        try expectPackageDbStack(&expected_stack, seeded.stack);
        try expectStringsEqual(&.{ "db1", "db2" }, seeded.env_paths);
        try testing.expectEqualStrings("RHC_PACKAGE_PATH", seeded.env_var.?);
        switch (try resolvePackageDbSearchPaths(allocator, seeded.stack, "/global", null)) {
            .ok => |paths| {
                defer allocator.free(paths);
                try expectStringsEqual(&.{ "db1", "db2" }, paths);
            },
            .@"error" => return error.TestUnexpectedResult,
        }
    }

    {
        const seeded = try seedPackageDbStackForPlatform(allocator, .{ .rhc_package_path = "db1:db2:" }, false);
        defer freeSeededPackageDbs(allocator, seeded);
        const expected_stack = [_]PackageDb{
            .{ .global = {} },
            .{ .specific = "db2" },
            .{ .specific = "db1" },
        };
        try expectPackageDbStack(&expected_stack, seeded.stack);
        try expectStringsEqual(&.{ "db1", "db2" }, seeded.env_paths);
        switch (try resolvePackageDbSearchPaths(allocator, seeded.stack, "/global", null)) {
            .ok => |paths| {
                defer allocator.free(paths);
                try expectStringsEqual(&.{ "db1", "db2", "/global" }, paths);
            },
            .@"error" => return error.TestUnexpectedResult,
        }
    }

    {
        const seeded = try seedPackageDbStackForPlatform(allocator, .{ .rhc_package_path = "db1:" }, false);
        defer freeSeededPackageDbs(allocator, seeded);
        const expected_stack = [_]PackageDb{
            .{ .global = {} },
            .{ .specific = "db1" },
        };
        try expectPackageDbStack(&expected_stack, seeded.stack);
    }

    {
        const seeded = try seedPackageDbStackForPlatform(allocator, .{ .rhc_package_path = "" }, false);
        defer freeSeededPackageDbs(allocator, seeded);
        const expected_stack = [_]PackageDb{.{ .specific = "." }};
        try expectPackageDbStack(&expected_stack, seeded.stack);
        try expectStringsEqual(&.{"."}, seeded.env_paths);
        try testing.expectEqualStrings("RHC_PACKAGE_PATH", seeded.env_var.?);
    }

    {
        const seeded = try seedPackageDbStackForPlatform(allocator, .{
            .rhc_package_path = "rhc-db",
            .ghc_package_path = "ghc-db",
        }, false);
        defer freeSeededPackageDbs(allocator, seeded);
        const expected_stack = [_]PackageDb{.{ .specific = "rhc-db" }};
        try expectPackageDbStack(&expected_stack, seeded.stack);
        try testing.expectEqualStrings("RHC_PACKAGE_PATH", seeded.env_var.?);
    }

    {
        const seeded = try seedPackageDbStackForPlatform(allocator, .{
            .rhc_package_path = "",
            .ghc_package_path = "ghc-db:other",
        }, false);
        defer freeSeededPackageDbs(allocator, seeded);
        const expected_stack = [_]PackageDb{.{ .specific = "." }};
        try expectPackageDbStack(&expected_stack, seeded.stack);
        try expectStringsEqual(&.{"."}, seeded.env_paths);
        try testing.expectEqualStrings("RHC_PACKAGE_PATH", seeded.env_var.?);
    }

    {
        const seeded = try seedPackageDbStackForPlatform(allocator, .{
            .ghc_package_path = "a;;b;",
        }, true);
        defer freeSeededPackageDbs(allocator, seeded);
        const expected_stack = [_]PackageDb{
            .{ .global = {} },
            .{ .specific = "b" },
            .{ .specific = "a" },
        };
        try expectPackageDbStack(&expected_stack, seeded.stack);
        try expectStringsEqual(&.{ "a", "b" }, seeded.env_paths);
        try testing.expectEqualStrings("GHC_PACKAGE_PATH", seeded.env_var.?);
    }
}

test "ghc_compat: parseDriverArgs seeds package path env and clears metadata" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();
    const sep = if (builtin.os.tag == .windows) ";" else ":";

    const env_value = try std.fmt.allocPrint(alloc, "db1{s}db2", .{sep});
    const opts_with_env = try expectParseOkWithEnv(alloc, &.{"Main.hs"}, .{
        .ghc_package_path = env_value,
    });
    const expected_stack = [_]PackageDb{
        .{ .specific = "db2" },
        .{ .specific = "db1" },
    };
    try expectPackageDbStack(&expected_stack, opts_with_env.package_db_stack);
    try expectStringsEqual(&.{ "db1", "db2" }, opts_with_env.env_package_db_paths);
    try testing.expectEqualStrings("GHC_PACKAGE_PATH", opts_with_env.env_package_db_source.?);

    const cleared = try expectParseOkWithEnv(alloc, &.{
        "-clear-package-db",
        "-package-db",
        "cli-db",
        "Main.hs",
    }, .{ .ghc_package_path = "bad-env-db" });
    const cleared_expected = [_]PackageDb{.{ .specific = "cli-db" }};
    try expectPackageDbStack(&cleared_expected, cleared.package_db_stack);
    try testing.expectEqual(@as(usize, 0), cleared.env_package_db_paths.len);
    try testing.expect(cleared.env_package_db_source == null);

    const rhc_precedence = try expectParseOkWithEnv(alloc, &.{"Main.hs"}, .{
        .rhc_package_path = "rhc-db",
        .ghc_package_path = "ghc-db",
    });
    const rhc_expected = [_]PackageDb{.{ .specific = "rhc-db" }};
    try expectPackageDbStack(&rhc_expected, rhc_precedence.package_db_stack);
    try expectStringsEqual(&.{"rhc-db"}, rhc_precedence.env_package_db_paths);
    try testing.expectEqualStrings("RHC_PACKAGE_PATH", rhc_precedence.env_package_db_source.?);

    const empty_rhc = try expectParseOkWithEnv(alloc, &.{"Main.hs"}, .{
        .rhc_package_path = "",
        .ghc_package_path = "ghc-db",
    });
    try testing.expectEqualStrings("RHC_PACKAGE_PATH", empty_rhc.env_package_db_source.?);
    if (builtin.os.tag == .windows) {
        try testing.expectEqual(@as(usize, 0), empty_rhc.package_db_stack.len);
        try testing.expectEqual(@as(usize, 0), empty_rhc.env_package_db_paths.len);
    } else {
        const empty_expected = [_]PackageDb{.{ .specific = "." }};
        try expectPackageDbStack(&empty_expected, empty_rhc.package_db_stack);
        try expectStringsEqual(&.{"."}, empty_rhc.env_package_db_paths);
    }

    const trailing_value = try std.fmt.allocPrint(alloc, "db1{s}", .{sep});
    const trailing = try expectParseOkWithEnv(alloc, &.{ "-no-global-package-db", "Main.hs" }, .{
        .ghc_package_path = trailing_value,
    });
    const trailing_expected = [_]PackageDb{.{ .specific = "db1" }};
    try expectPackageDbStack(&trailing_expected, trailing.package_db_stack);
    try expectStringsEqual(&.{"db1"}, trailing.env_package_db_paths);
    try testing.expectEqualStrings("GHC_PACKAGE_PATH", trailing.env_package_db_source.?);

    const no_user = try expectParseOkWithEnv(alloc, &.{
        "-user-package-db",
        "-no-user-package-db",
        "Main.hs",
    }, .{ .ghc_package_path = "db1" });
    const no_user_expected = [_]PackageDb{.{ .specific = "db1" }};
    try expectPackageDbStack(&no_user_expected, no_user.package_db_stack);
}

test "ghc_compat: parseDriverArgs handles -no-global-package-db sequentially" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const default_removed = try expectParseOk(alloc, &.{ "-no-global-package-db", "Main.hs" });
    try expectPackageDbStack(&.{}, default_removed.package_db_stack);

    const removed_readded = try expectParseOk(alloc, &.{
        "-global-package-db",
        "-global-package-db",
        "-package-db",
        "a",
        "-no-global-package-db",
        "-global-package-db",
        "Main.hs",
    });
    const readded_expected = [_]PackageDb{
        .{ .specific = "a" },
        .{ .global = {} },
    };
    try expectPackageDbStack(&readded_expected, removed_readded.package_db_stack);

    const clear_readd = try expectParseOk(alloc, &.{
        "-clear-package-db",
        "-no-global-package-db",
        "-global-package-db",
        "Main.hs",
    });
    const clear_expected = [_]PackageDb{.{ .global = {} }};
    try expectPackageDbStack(&clear_expected, clear_readd.package_db_stack);
}

test "ghc_compat: resolvePackageDbSearchPaths reverses stack and maps entries" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const stack = [_]PackageDb{
        .{ .global = {} },
        .{ .specific = "low" },
        .{ .user = {} },
        .{ .specific = "high" },
        .{ .specific = "high" },
    };
    switch (try resolvePackageDbSearchPaths(alloc, &stack, "/boot/global", "/home/u/.rhc/store/triple")) {
        .ok => |paths| try expectStringsEqual(
            &.{ "high", "high", "/home/u/.rhc/store/triple", "low", "/boot/global" },
            paths,
        ),
        .@"error" => |msg| {
            std.debug.print("unexpected resolution error: {s}\n", .{msg});
            return error.TestUnexpectedResult;
        },
    }

    const no_user_stack = [_]PackageDb{
        .{ .global = {} },
        .{ .specific = "pkg" },
    };
    switch (try resolvePackageDbSearchPaths(alloc, &no_user_stack, "/boot/global", null)) {
        .ok => |paths| try expectStringsEqual(&.{ "pkg", "/boot/global" }, paths),
        .@"error" => |msg| {
            std.debug.print("unexpected resolution error without user db: {s}\n", .{msg});
            return error.TestUnexpectedResult;
        },
    }

    const empty_stack = [_]PackageDb{};
    switch (try resolvePackageDbSearchPaths(alloc, &empty_stack, "/boot/global", null)) {
        .ok => |paths| try expectStringsEqual(&.{}, paths),
        .@"error" => |msg| {
            std.debug.print("unexpected resolution error for empty stack: {s}\n", .{msg});
            return error.TestUnexpectedResult;
        },
    }

    const user_stack = [_]PackageDb{.{ .user = {} }};
    switch (try resolvePackageDbSearchPaths(alloc, &user_stack, "/boot/global", null)) {
        .ok => {
            std.debug.print("expected user package db resolution error\n", .{});
            return error.TestUnexpectedResult;
        },
        .@"error" => |msg| {
            try testing.expect(std.mem.indexOf(u8, msg, "user package database") != null);
            try testing.expect(std.mem.indexOf(u8, msg, "HOME") != null);
        },
    }
}

test "ghc_compat: resolvePackageDbSearchPaths frees accumulated paths on user-db error" {
    const stack = [_]PackageDb{
        .{ .user = {} },
        .{ .specific = "higher" },
        .{ .global = {} },
    };
    switch (try resolvePackageDbSearchPaths(testing.allocator, &stack, "/boot/global", null)) {
        .ok => {
            std.debug.print("expected user package db resolution error\n", .{});
            return error.TestUnexpectedResult;
        },
        .@"error" => |msg| {
            try testing.expectEqualStrings(missing_user_package_db_message, msg);
        },
    }
}

test "ghc_compat: parseDriverArgs handles package-env and modes" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const attached = try expectParseOk(alloc, &.{ "-package-env=-", "Main.hs" });
    try testing.expect(attached.package_env_clear);

    const separate = try expectParseOk(alloc, &.{ "-package-env", "-", "Main.hs" });
    try testing.expect(separate.package_env_clear);

    try expectParseError(alloc, &.{ "-package-env=foo", "Main.hs" }, &.{"only -package-env=-"});
    try expectParseError(alloc, &.{ "-package-env", "foo", "Main.hs" }, &.{"only -package-env=-"});
    try expectParseError(alloc, &.{ "-package-env", "Main.hs" }, &.{"only -package-env=-"});
    try expectParseError(alloc, &.{ "Main.hs", "-package-env" }, &.{"-package-env requires an argument"});
}

test "ghc_compat: parseDriverArgs rejects unsupported codegen and language flags" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const codegen_flags = [_][]const u8{
        "-fllvm",
        "-dynamic",
        "-prof",
        "-threaded",
        "-fPIC",
        "-fno-code",
        "-fwrite-ide-info",
        "-optc-O2",
        "-optl-lm",
        "-opta-x",
        "-lm",
        "-L/tmp",
    };
    for (codegen_flags) |flag| {
        const args = [_][]const u8{ flag, "Main.hs" };
        try expectParseError(alloc, &args, &.{ "unsupported codegen-changing flag", flag });
    }

    try expectParseError(alloc, &.{ "-XArrows", "Main.hs" }, &.{ "unsupported language extension", "-XHaskell2010", "-XArrows" });
    try expectParseError(alloc, &.{ "-X", "Main.hs" }, &.{ "unsupported language extension", "-XHaskell2010", "'-X'" });
    try expectParseError(alloc, &.{ "-XNoSuchExtension", "Main.hs" }, &.{ "unsupported language extension", "-XNoSuchExtension" });
    try expectParseError(alloc, &.{ "-XTypeapplications", "Main.hs" }, &.{ "unsupported language extension", "-XTypeapplications" });
    try expectParseError(alloc, &.{ "--frobnicate", "Main.hs" }, &.{ "unsupported option", "--frobnicate" });
}

test "ghc_compat: parseDriverArgs accepts every advertised -X language extension" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    inline for (std.meta.fields(ast.LanguageExtension)) |field| {
        const flag = "-X" ++ field.name;
        const opts = try expectParseOk(alloc, &.{ flag, "Main.hs" });
        const ext = std.meta.stringToEnum(ast.LanguageExtension, field.name).?;
        try testing.expect(opts.language_extensions.contains(ext));
        try testing.expectEqual(@as(usize, 1), opts.language_extensions.count());
        try testing.expect(!opts.haskell2010);
    }
}

test "ghc_compat: parseDriverArgs -X ordering, edition and idempotence" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const repeated = try expectParseOk(alloc, &.{
        "-XTypeApplications",
        "-XNoImplicitPrelude",
        "-XTypeApplications",
        "Main.hs",
    });
    try testing.expect(repeated.language_extensions.contains(.TypeApplications));
    try testing.expect(repeated.language_extensions.contains(.NoImplicitPrelude));
    try testing.expectEqual(@as(usize, 2), repeated.language_extensions.count());

    // GHC keeps explicit -X flags regardless of where -XHaskell2010 appears.
    const edition_after = try expectParseOk(alloc, &.{
        "-XNoImplicitPrelude",
        "-XOverloadedStrings",
        "-XHaskell2010",
        "-XTypeApplications",
        "Main.hs",
    });
    try testing.expect(edition_after.haskell2010);
    try testing.expect(edition_after.language_extensions.contains(.NoImplicitPrelude));
    try testing.expect(edition_after.language_extensions.contains(.OverloadedStrings));
    try testing.expect(edition_after.language_extensions.contains(.TypeApplications));
    try testing.expectEqual(@as(usize, 3), edition_after.language_extensions.count());

    const before_and_after = try expectParseOk(alloc, &.{
        "-XHaskell2010",
        "-XNoImplicitPrelude",
        "-XHaskell2010",
        "Main.hs",
    });
    try testing.expect(before_and_after.haskell2010);
    try testing.expect(before_and_after.language_extensions.contains(.NoImplicitPrelude));
    try testing.expectEqual(@as(usize, 1), before_and_after.language_extensions.count());

    const edition_only = try expectParseOk(alloc, &.{
        "-XHaskell2010",
        "Main.hs",
    });
    try testing.expect(edition_only.haskell2010);
    try testing.expectEqual(@as(usize, 0), edition_only.language_extensions.count());
}

test "ghc_compat: resolveInputs resolves files and modules over import path" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try testTmpDirPath(alloc, &tmp);

    try tmp.dir.writeFile(io, .{ .sub_path = "Main.hs", .data = "module Main where\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "Helper.hs", .data = "module Helper where\n" });
    try tmp.dir.createDirPath(io, "Data");
    try tmp.dir.writeFile(io, .{ .sub_path = "Data/Foo.hs", .data = "module Data.Foo where\n" });

    const main_path = try std.fs.path.join(alloc, &.{ dir, "Main.hs" });
    const helper_path = try std.fs.path.join(alloc, &.{ dir, "Helper.hs" });
    const data_foo_path = try std.fs.path.join(alloc, &.{ dir, "Data", "Foo.hs" });

    const opts = DriverOptions{
        .inputs = &.{ main_path, "Helper", "Data.Foo" },
        .import_paths = &.{dir},
    };
    switch (try resolveInputs(alloc, io, &opts)) {
        .@"error" => |msg| {
            std.debug.print("unexpected resolve error: {s}\n", .{msg});
            return error.TestUnexpectedResult;
        },
        .ok => |files| {
            try testing.expectEqual(@as(usize, 3), files.len);
            try testing.expectEqualStrings(main_path, files[0]);
            try testing.expectEqualStrings(helper_path, files[1]);
            try testing.expectEqualStrings(data_foo_path, files[2]);
        },
    }
}

test "ghc_compat: resolveInputs rejects missing modules and missing files" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try testTmpDirPath(alloc, &tmp);

    const missing_module = DriverOptions{
        .inputs = &.{"NoSuchModule"},
        .import_paths = &.{dir},
    };
    try expectResolveError(alloc, io, &missing_module, &.{ "cannot find module", "NoSuchModule" });

    const missing_path = try std.fs.path.join(alloc, &.{ dir, "missing.hs" });
    const missing_file = DriverOptions{
        .inputs = &.{missing_path},
        .import_paths = &.{dir},
    };
    try expectResolveError(alloc, io, &missing_file, &.{ "file not found", "missing.hs" });
}

test "ghc_compat: resolveInputs rejects foreign inputs with kind-specific diagnostics" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();
    const io = testing.io;

    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try testTmpDirPath(alloc, &tmp);

    try tmp.dir.writeFile(io, .{ .sub_path = "Main.hs", .data = "module Main where\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "existing.c", .data = "int main(void) { return 0; }\n" });
    const main_path = try std.fs.path.join(alloc, &.{ dir, "Main.hs" });

    const cases = [_]struct { name: []const u8, label: []const u8, reason: []const u8 }{
        .{ .name = "foo.c", .label = "C/C++ source", .reason = "rhc does not compile C/C++ code" },
        .{ .name = "foo.cc", .label = "C/C++ source", .reason = "rhc does not compile C/C++ code" },
        .{ .name = "foo.cp", .label = "C/C++ source", .reason = "rhc does not compile C/C++ code" },
        .{ .name = "foo.cpp", .label = "C/C++ source", .reason = "rhc does not compile C/C++ code" },
        .{ .name = "foo.cxx", .label = "C/C++ source", .reason = "rhc does not compile C/C++ code" },
        .{ .name = "foo.c++", .label = "C/C++ source", .reason = "rhc does not compile C/C++ code" },
        .{ .name = "foo.C", .label = "C/C++ source", .reason = "rhc does not compile C/C++ code" },
        .{ .name = "foo.m", .label = "C/C++ source", .reason = "rhc does not compile C/C++ code" },
        .{ .name = "foo.mm", .label = "C/C++ source", .reason = "rhc does not compile C/C++ code" },
        .{ .name = "foo.s", .label = "assembly source", .reason = "rhc does not assemble" },
        .{ .name = "foo.S", .label = "assembly source", .reason = "rhc does not assemble" },
        .{ .name = "foo.asm", .label = "assembly source", .reason = "rhc does not assemble" },
        .{ .name = "foo.o", .label = "object file", .reason = "rhc does not link object files" },
        .{ .name = "foo.obj", .label = "object file", .reason = "rhc does not link object files" },
        .{ .name = "libfoo.a", .label = "archive/shared library", .reason = "rhc does not link archives or shared libraries" },
        .{ .name = "libfoo.so", .label = "archive/shared library", .reason = "rhc does not link archives or shared libraries" },
        .{ .name = "libfoo.dylib", .label = "archive/shared library", .reason = "rhc does not link archives or shared libraries" },
        .{ .name = "foo.dll", .label = "archive/shared library", .reason = "rhc does not link archives or shared libraries" },
        .{ .name = "foo.lib", .label = "archive/shared library", .reason = "rhc does not link archives or shared libraries" },
        .{ .name = "foo.cmm", .label = "Cmm source", .reason = "rhc does not compile Cmm code" },
    };
    for (cases) |case| {
        const opts = DriverOptions{
            .inputs = &.{case.name},
            .import_paths = &.{dir},
        };
        const expected = try std.fmt.allocPrint(alloc, "unsupported {s} input '{s}'", .{ case.label, case.name });
        try expectResolveError(alloc, io, &opts, &.{
            expected,
            "only Haskell source files (.hs) are supported",
            case.reason,
        });
    }

    const existing_c = try std.fs.path.join(alloc, &.{ dir, "existing.c" });
    const existing_opts = DriverOptions{ .inputs = &.{existing_c} };
    try expectResolveError(alloc, io, &existing_opts, &.{
        existing_c,
        "C/C++ source input",
        "only Haskell source files (.hs) are supported",
        "rhc does not compile C/C++ code",
    });

    const missing_foreign = try std.fs.path.join(alloc, &.{ dir, "missing.o" });
    const missing_foreign_opts = DriverOptions{ .inputs = &.{missing_foreign} };
    try expectResolveError(alloc, io, &missing_foreign_opts, &.{
        missing_foreign,
        "object file input",
        "only Haskell source files (.hs) are supported",
        "rhc does not link object files",
    });

    const mixed_hs_first = DriverOptions{
        .inputs = &.{ main_path, "foo.c" },
        .import_paths = &.{dir},
    };
    try expectResolveError(alloc, io, &mixed_hs_first, &.{
        "foo.c",
        "C/C++ source input",
        "only Haskell source files (.hs) are supported",
    });

    const mixed_foreign_first = DriverOptions{
        .inputs = &.{ "foo.c", main_path },
        .import_paths = &.{dir},
    };
    try expectResolveError(alloc, io, &mixed_foreign_first, &.{
        "foo.c",
        "C/C++ source input",
        "only Haskell source files (.hs) are supported",
    });
}

test "ghc_compat: handleQuery --numeric-version and --print-*" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const ctx = QueryContext{
        .libdir = "/opt/rhc/lib",
        .global_package_db = "/opt/rhc/lib/rhc-store",
    };

    try expectQueryOutput(alloc, &.{"--numeric-version"}, ctx, "0.1.0\n");
    try expectQueryOutput(alloc, &.{"--print-libdir"}, ctx, "/opt/rhc/lib\n");
    try expectQueryOutput(alloc, &.{ "-package-env=-", "--print-global-package-db" }, ctx, "/opt/rhc/lib/rhc-store\n");
    try expectQueryOutput(alloc, &.{ "-package-env=-", "--print-libdir", "-hide-all-packages" }, ctx, "/opt/rhc/lib\n");
    try expectQueryOutput(alloc, &.{ "-package-env", "-", "--print-libdir" }, ctx, "/opt/rhc/lib\n");

    try testing.expect((try handleQuery(alloc, &.{ "--make", "Main.hs" }, ctx)) == null);

    try expectQueryError(alloc, &.{ "--info", "--make" }, ctx, &.{ "unsupported argument in query mode", "--make" });
    try expectQueryError(alloc, &.{ "-package-env=other", "--info" }, ctx, &.{"only -package-env=-"});
    try expectQueryError(alloc, &.{ "-package-env", "other", "--info" }, ctx, &.{"only -package-env=-"});
}

test "ghc_compat: handleQuery --info is a Haskell-Readable association list" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();

    const ctx = QueryContext{
        .libdir = "/tmp/rhc \"lib\"\\bin",
        .global_package_db = "/tmp/rhc/db\nline",
    };

    const outcome = (try handleQuery(alloc, &.{ "-package-env=-", "--info" }, ctx)).?;
    const info = switch (outcome) {
        .output => |text| text,
        .@"error" => |msg| {
            std.debug.print("unexpected --info error: {s}\n", .{msg});
            return error.TestUnexpectedResult;
        },
    };

    const Pair = struct { key: []const u8, value: []const u8 };
    const Reader = struct {
        allocator: Allocator,
        text: []const u8,
        pos: usize = 0,

        fn expectChar(self: *@This(), c: u8) !void {
            if (self.pos >= self.text.len or self.text[self.pos] != c) {
                std.debug.print("expected '{c}' at {d} in: {s}\n", .{ c, self.pos, self.text });
                return error.TestUnexpectedResult;
            }
            self.pos += 1;
        }

        fn parseString(self: *@This(), out: *std.ArrayListUnmanaged(u8)) !void {
            try self.expectChar('"');
            while (self.pos < self.text.len) {
                const c = self.text[self.pos];
                self.pos += 1;
                if (c == '"') return;
                if (c != '\\') {
                    try out.append(self.allocator, c);
                    continue;
                }
                if (self.pos >= self.text.len) return error.TestUnexpectedResult;
                const esc = self.text[self.pos];
                self.pos += 1;
                switch (esc) {
                    '\\' => try out.append(self.allocator, '\\'),
                    '"' => try out.append(self.allocator, '"'),
                    'n' => try out.append(self.allocator, '\n'),
                    'r' => try out.append(self.allocator, '\r'),
                    't' => try out.append(self.allocator, '\t'),
                    'x' => {
                        if (self.pos + 2 > self.text.len) return error.TestUnexpectedResult;
                        const byte = std.fmt.parseInt(u8, self.text[self.pos .. self.pos + 2], 16) catch return error.TestUnexpectedResult;
                        self.pos += 2;
                        if (self.pos + 2 > self.text.len or self.text[self.pos] != '\\' or self.text[self.pos + 1] != '&') {
                            return error.TestUnexpectedResult;
                        }
                        self.pos += 2;
                        try out.append(self.allocator, byte);
                    },
                    else => return error.TestUnexpectedResult,
                }
            }
            return error.TestUnexpectedResult;
        }
    };

    var pairs: std.ArrayListUnmanaged(Pair) = .empty;
    var reader = Reader{ .allocator = alloc, .text = info };
    try reader.expectChar('[');
    while (true) {
        if (reader.pos < reader.text.len and reader.text[reader.pos] == ']') break;
        try reader.expectChar('(');
        var key_buf: std.ArrayListUnmanaged(u8) = .empty;
        try reader.parseString(&key_buf);
        try reader.expectChar(',');
        var value_buf: std.ArrayListUnmanaged(u8) = .empty;
        try reader.parseString(&value_buf);
        try reader.expectChar(')');
        try pairs.append(alloc, .{ .key = key_buf.items, .value = value_buf.items });
        if (reader.pos < reader.text.len and reader.text[reader.pos] == ',') {
            reader.pos += 1;
            continue;
        }
        break;
    }
    try reader.expectChar(']');
    try testing.expect(reader.pos == reader.text.len or reader.text[reader.pos] == '\n');

    const expected_platform = try platformTriple(alloc);
    var platform_parts = std.mem.splitScalar(u8, expected_platform, '-');
    try testing.expect(platform_parts.next() != null);
    try testing.expectEqualStrings("unknown", platform_parts.next() orelse "");
    try testing.expect(platform_parts.next() != null);
    try testing.expect(platform_parts.next() == null);

    const required = [_]struct { key: []const u8, value: []const u8 }{
        .{ .key = "GHC version", .value = version },
        .{ .key = "Project version", .value = version },
        .{ .key = "Project Unit Id", .value = "rhc-0.1.0" },
        .{ .key = "Target platform", .value = expected_platform },
        .{ .key = "C compiler command", .value = "cc" },
        .{ .key = "C compiler flags", .value = "" },
        .{ .key = "C++ compiler command", .value = "c++" },
        .{ .key = "C++ compiler flags", .value = "" },
        .{ .key = "C compiler link flags", .value = "" },
        .{ .key = "ld command", .value = "ld" },
        .{ .key = "ld flags", .value = "" },
        .{ .key = "ar command", .value = "ar" },
        .{ .key = "strip command", .value = "strip" },
        .{ .key = "Have interpreter", .value = "NO" },
        .{ .key = "Support Backpack", .value = "NO" },
        .{ .key = "Uses unit IDs", .value = "YES" },
        .{ .key = "RTS ways", .value = "v" },
        .{ .key = "LibDir", .value = ctx.libdir },
        .{ .key = "Global Package DB", .value = ctx.global_package_db },
    };
    for (required) |req| {
        var found = false;
        for (pairs.items) |pair| {
            if (std.mem.eql(u8, pair.key, req.key)) {
                try testing.expectEqualStrings(req.value, pair.value);
                found = true;
                break;
            }
        }
        try testing.expect(found);
    }
}

test "ghc_compat: handleQuery supported languages/extensions match LanguageExtension" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();
    const ctx = QueryContext{ .libdir = "/lib", .global_package_db = "/lib/db" };

    var expected: std.ArrayListUnmanaged(u8) = .empty;
    try expected.appendSlice(alloc, "Haskell2010\n");
    inline for (std.meta.fields(ast.LanguageExtension)) |field| {
        try expected.appendSlice(alloc, field.name);
        try expected.append(alloc, '\n');
    }
    const languages = try formatSupportedLanguages(alloc);
    try testing.expectEqualStrings(expected.items, languages);
    try testing.expect(std.mem.startsWith(u8, languages, "Haskell2010\n"));
    try testing.expect(std.mem.indexOf(u8, languages, "NoImplicitPrelude\n") != null);
    try testing.expect(std.mem.indexOf(u8, languages, "OverloadedStrings\n") != null);

    try expectQueryOutput(alloc, &.{"--supported-languages"}, ctx, languages);
    try expectQueryOutput(alloc, &.{ "-package-env=-", "--supported-languages" }, ctx, languages);
    try expectQueryOutput(alloc, &.{"--supported-extensions"}, ctx, languages);
}

test "ghc_compat: handleQuery --show-options and -package-env=- tolerance" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const alloc = arena_state.allocator();
    const ctx = QueryContext{ .libdir = "/lib", .global_package_db = "/lib/db" };

    const outcome = (try handleQuery(alloc, &.{"--show-options"}, ctx)).?;
    const output = switch (outcome) {
        .output => |text| text,
        .@"error" => |msg| {
            std.debug.print("unexpected --show-options error: {s}\n", .{msg});
            return error.TestUnexpectedResult;
        },
    };
    try testing.expect(std.mem.indexOf(u8, output, "--make\n") != null);
    try testing.expect(std.mem.indexOf(u8, output, "-O2\n") != null);
    try testing.expect(std.mem.indexOf(u8, output, "-package-db\n") != null);
    try testing.expect(std.mem.indexOf(u8, output, "-clear-package-db\n") != null);
    try testing.expect(std.mem.indexOf(u8, output, "-global-package-db\n") != null);
    try testing.expect(std.mem.indexOf(u8, output, "-user-package-db\n") != null);
    try testing.expect(std.mem.indexOf(u8, output, "-no-user-package-db\n") != null);
    try testing.expect(std.mem.indexOf(u8, output, "-no-global-package-db\n") != null);
    try testing.expect(std.mem.indexOf(u8, output, "-c\n") != null);
    try testing.expect(std.mem.indexOf(u8, output, "-I\n") != null);
    try testing.expect(std.mem.indexOf(u8, output, "-optP\n") != null);
    try testing.expect(std.mem.indexOf(u8, output, "-cpp") == null);
    try testing.expect(std.mem.indexOf(u8, output, "-XCPP") == null);
    const supported = try formatSupportedLanguages(alloc);
    var supported_lines = std.mem.splitScalar(u8, supported, '\n');
    while (supported_lines.next()) |name| {
        if (name.len == 0) continue;
        const option = try std.fmt.allocPrint(alloc, "-X{s}\n", .{name});
        try testing.expect(std.mem.indexOf(u8, output, option) != null);
    }
    inline for (std.meta.fields(ast.LanguageExtension)) |field| {
        try testing.expect(std.mem.indexOf(u8, output, "-X" ++ field.name ++ "\n") != null);
    }
    try testing.expect(std.mem.indexOf(u8, output, "--info\n") != null);

    try expectQueryOutput(alloc, &.{ "-package-env=-", "--show-options" }, ctx, output);

    var lines: usize = 0;
    var it = std.mem.splitScalar(u8, output, '\n');
    while (it.next()) |line| {
        if (line.len == 0) continue;
        lines += 1;
        try testing.expect(line[0] == '-');
    }
    try testing.expect(lines > 20);
}
