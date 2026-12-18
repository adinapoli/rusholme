//! GHC/Cabal-compatible `rhc pkg` protocol subset.
//!
//! This module implements the package-database protocol that Cabal's
//! `Distribution.Simple.Program.HcPkg` drives when `rhc` is the compiler:
//!
//! | Cabal `HcPkg` call | argv shape |
//! |---|---|
//! | `init` | `init <path>` (positional; `--package-db=<path>` is also accepted) |
//! | `dump` | `dump --global\|--user\|--package-db=<path> -v0` |
//! | `register` | `update -` / `register -` with the IPI on stdin, `--global --no-user-package-db` plus repeatable `--package-db=<path>`, optional `--enable-multi-instance` / `--force-files`, `-v0` |
//! | `recache` | `recache --package-db=<path> -v0` |
//!
//! Target DB selection follows `registrationPackageDB = safeLast`: the last
//! selector in the stack wins.  `-v*`, `--no-user-package-db`,
//! `--enable-multi-instance` and `--force-files` are accepted as no-ops.
//!
//! ## InstalledPackageInfo shape
//!
//! Fields appear at column 0 as `name: value` with continuation lines
//! indented.  The supported subset matches Cabal's
//! `Distribution.Types.InstalledPackageInfo.FieldGrammar`:
//! `name`, `version`, `id`, optional `key`, optional alphanumeric `abi`,
//! `exposed`, whitespace-separated `exposed-modules` and `depends`, and
//! optional `import-dirs` / `library-dirs`.  Unknown fields are ignored on
//! input.  `dump` emits blocks separated by the exact line `\n---\n`, and
//! accepts completely empty output as an empty database.
//!
//! ## Package database mapping
//!
//! - Explicit `--package-db=<path>` is a GHC-style directory of `*.conf`
//!   files.  A store root containing `package.conf.d/` resolves its entries
//!   directory to that subdirectory for both reads and writes.
//! - `--global` resolves to the baked boot-store path passed from
//!   `main.zig` (`getDefaultPackageDb()`), which currently points at
//!   `zig-out/lib/rhc-store` rather than a `package.conf.d` (from #1029).
//! - `--user` resolves to `~/.rhc/store/<triple>/package.conf.d`; a missing
//!   user DB is treated as empty for reads (`dump`/`recache`).  Write
//!   commands (`update`/`register`) require the directory to exist and report
//!   a missing package database instead of implicitly creating it.
//! - `.conf` entries that are JSON (the existing `#650` store format) are
//!   synthesized as IPI text with legacy `id = key = name-version`, `abi`
//!   from the store hash, `exposed: True`, and `install_path` as
//!   `import-dirs` / `library-dirs`.
//! - GHC-text `.conf` entries are echoed verbatim after validation so all
//!   Cabal fields round-trip.
//! - `<db>/<pkg>-<version>/<pkg>-<version>.rhc-pkg` package-layout
//!   descriptors (from #837) are parsed and synthesized with the same legacy
//!   `id = name-version` mapping.  Descriptors are merged with `.conf`
//!   entries rather than suppressed once a `.conf` entry exists.
//! - IPI list fields are emitted and parsed with Cabal `showToken`-style
//!   quoting and escaping; synthesized `name`, `version`, `id`, `key`,
//!   `exposed-modules` and `depends` values are validated before formatting so
//!   untrusted descriptor/store metadata cannot inject fields.
//!
//! `update`/`register` atomically write the raw incoming IPI text to
//! `<entries-dir>/<id>.conf` via a temporary file and rename (normalizing the
//! trailing newline) so Cabal-specific fields survive; `register` rejects an
//! existing entry, `update` overwrites it.  `recache` validates every entry
//! and has no binary cache to write.
//!
//! ## Limitations and follow-ups
//!
//! - Legacy `id = key = name-version` cannot represent multiple instances of
//!   the same package (`--enable-multi-instance` is a no-op), writes are not
//!   serialized by a lock, and `recache` does not write a binary package
//!   cache: tracked in: https://github.com/adinapoli/rusholme/issues/1047
//! - Remaining `HcPkg` commands (`list`, `expose`, `hide`, `unregister`),
//!   global DB `package.conf.d` layout unification with #1029/#837, and the
//!   mixed-root merge policy need a dedicated design pass: tracked in:
//!   https://github.com/adinapoli/rusholme/issues/1048
//! - Package-layout descriptors (from #837):
//!   https://github.com/adinapoli/rusholme/issues/837
//! - Baked global database path (from #1029):
//!   https://github.com/adinapoli/rusholme/issues/1029
//! - Protocol slice implementation: https://github.com/adinapoli/rusholme/issues/1038

const std = @import("std");
const Io = std.Io;
const File = Io.File;
const store = @import("store.zig");
const descriptor = @import("descriptor.zig");

// ── Public types ─────────────────────────────────────────────────────────────

/// A parsed or synthesized InstalledPackageInfo (the Cabal field subset).
pub const Ipi = struct {
    name: []const u8,
    version: []const u8,
    id: []const u8,
    key: ?[]const u8 = null,
    abi: ?[]const u8 = null,
    exposed: bool = false,
    exposed_modules: []const []const u8 = &.{},
    depends: []const []const u8 = &.{},
    import_dirs: []const []const u8 = &.{},
    library_dirs: []const []const u8 = &.{},

    /// Free an owned `Ipi` (as returned by `parseIpi`).
    pub fn deinit(self: Ipi, alloc: std.mem.Allocator) void {
        alloc.free(self.name);
        alloc.free(self.version);
        alloc.free(self.id);
        if (self.key) |k| alloc.free(k);
        if (self.abi) |a| alloc.free(a);
        freeStringList(alloc, self.exposed_modules);
        freeStringList(alloc, self.depends);
        freeStringList(alloc, self.import_dirs);
        freeStringList(alloc, self.library_dirs);
    }
};

/// Database selector accepted by `dump` / `update` / `register` / `recache`.
pub const Selector = union(enum) {
    global,
    user,
    explicit: []const u8,
};

/// Input source for `update` / `register` when the argument is `-`.
pub const StdinSource = union(enum) {
    /// Read from process standard input (CLI default).
    inherit,
    /// Use the supplied bytes instead (tests / embedders).
    data: []const u8,
};

/// Runtime context for `run`.
pub const Context = struct {
    /// Baked global package database path (from `main.zig`).
    global_db: ?[]const u8 = null,
    /// Override for the user package database path (tests).
    user_db: ?[]const u8 = null,
    /// Stdin source for `update -` / `register -`.
    stdin: StdinSource = .inherit,
};

/// Whether `update`/`register` registers a new entry or overwrites one.
pub const WriteMode = enum { register, update };

// ── Structured diagnostics ───────────────────────────────────────────────────

/// Stable user-facing diagnostic codes for the package protocol.  Every
/// failure maps to one of these; raw Zig error names are never printed.
pub const DiagKind = enum {
    missing_subcommand,
    unknown_subcommand,
    unknown_option,
    missing_path,
    multiple_paths,
    missing_db_path,
    missing_selector,
    missing_input,
    too_many_args,
    unexpected_argument,
    global_db_unavailable,
    home_unset,
    db_not_found,
    db_not_directory,
    db_not_empty,
    path_not_directory,
    duplicate_package,
    invalid_separator,
    ipi_missing_name,
    ipi_missing_version,
    ipi_invalid_id,
    ipi_invalid_key,
    ipi_invalid_exposed,
    ipi_invalid_abi,
    ipi_invalid_name,
    ipi_invalid_version,
    ipi_invalid_module,
    ipi_invalid_depends,
    ipi_malformed_line,
    invalid_conf_file,
    invalid_package_descriptor,
    stdin_read_failed,
    input_read_failed,
    init_failed,
    io_error,
};

/// A structured, side-effect-free user diagnostic.
pub const Diagnostic = struct {
    kind: DiagKind,
    command: []const u8 = "pkg",
    subject: []const u8 = "",
    detail: []const u8 = "",

    pub fn write(self: Diagnostic, w: *Io.Writer) !void {
        switch (self.kind) {
            .missing_subcommand => try w.writeAll("rhc pkg: missing package subcommand\n"),
            .unknown_subcommand => try w.print("rhc pkg: unknown package subcommand '{s}'\n", .{self.subject}),
            .unknown_option => try w.print("rhc pkg {s}: unknown option '{s}'\n", .{ self.command, self.subject }),
            .missing_path => try w.print("rhc pkg {s}: --package-db requires a path\n", .{self.command}),
            .multiple_paths => try w.print("rhc pkg {s}: multiple package database paths\n", .{self.command}),
            .missing_db_path => try w.print("rhc pkg {s}: missing package database path\n", .{self.command}),
            .missing_selector => try w.print(
                "rhc pkg {s}: missing package database selector (expected --global, --user, or --package-db=<path>)\n",
                .{self.command},
            ),
            .missing_input => try w.print(
                "rhc pkg {s}: missing package info argument ('-' for stdin or a file path)\n",
                .{self.command},
            ),
            .too_many_args => try w.print("rhc pkg {s}: too many arguments\n", .{self.command}),
            .unexpected_argument => try w.print(
                "rhc pkg {s}: unexpected argument '{s}'\n",
                .{ self.command, self.subject },
            ),
            .global_db_unavailable => try w.print(
                "rhc pkg {s}: global package database is not configured\n",
                .{self.command},
            ),
            .home_unset => try w.print(
                "rhc pkg {s}: cannot resolve user package database: HOME is not set\n",
                .{self.command},
            ),
            .db_not_found => try w.print(
                "rhc pkg {s}: package database not found: {s}\n",
                .{ self.command, self.subject },
            ),
            .db_not_directory => try w.print(
                "rhc pkg {s}: package database is not a directory: {s}\n",
                .{ self.command, self.subject },
            ),
            .db_not_empty => try w.print(
                "rhc pkg {s}: package database directory is not empty: {s}\n",
                .{ self.command, self.subject },
            ),
            .path_not_directory => try w.print(
                "rhc pkg {s}: path is not a directory: {s}\n",
                .{ self.command, self.subject },
            ),
            .duplicate_package => try w.print(
                "rhc pkg {s}: package is already registered in {s}\n",
                .{ self.command, self.subject },
            ),
            .invalid_separator => try w.print(
                "rhc pkg {s}: package info contains a package separator line\n",
                .{self.command},
            ),
            .ipi_missing_name => try w.print(
                "rhc pkg {s}: invalid InstalledPackageInfo: missing name\n",
                .{self.command},
            ),
            .ipi_missing_version => try w.print(
                "rhc pkg {s}: invalid InstalledPackageInfo: missing version\n",
                .{self.command},
            ),
            .ipi_invalid_id => try w.print(
                "rhc pkg {s}: invalid InstalledPackageInfo: invalid package id\n",
                .{self.command},
            ),
            .ipi_invalid_key => try w.print(
                "rhc pkg {s}: invalid InstalledPackageInfo: invalid key value\n",
                .{self.command},
            ),
            .ipi_invalid_exposed => try w.print(
                "rhc pkg {s}: invalid InstalledPackageInfo: invalid exposed value\n",
                .{self.command},
            ),
            .ipi_invalid_abi => try w.print(
                "rhc pkg {s}: invalid InstalledPackageInfo: invalid abi value\n",
                .{self.command},
            ),
            .ipi_invalid_name => try w.print(
                "rhc pkg {s}: invalid InstalledPackageInfo: invalid name value\n",
                .{self.command},
            ),
            .ipi_invalid_version => try w.print(
                "rhc pkg {s}: invalid InstalledPackageInfo: invalid version value\n",
                .{self.command},
            ),
            .ipi_invalid_module => try w.print(
                "rhc pkg {s}: invalid InstalledPackageInfo: invalid exposed-modules value\n",
                .{self.command},
            ),
            .ipi_invalid_depends => try w.print(
                "rhc pkg {s}: invalid InstalledPackageInfo: invalid depends value\n",
                .{self.command},
            ),
            .ipi_malformed_line => try w.print(
                "rhc pkg {s}: invalid InstalledPackageInfo: malformed field\n",
                .{self.command},
            ),
            .invalid_conf_file => try w.print(
                "rhc pkg {s}: invalid package database entry in {s}\n",
                .{ self.command, self.subject },
            ),
            .invalid_package_descriptor => try w.print(
                "rhc pkg {s}: invalid package descriptor in {s}\n",
                .{ self.command, self.subject },
            ),
            .stdin_read_failed => try w.print(
                "rhc pkg {s}: cannot read standard input: {s}\n",
                .{ self.command, self.detail },
            ),
            .input_read_failed => try w.print(
                "rhc pkg {s}: cannot read package info file {s}: {s}\n",
                .{ self.command, self.subject, self.detail },
            ),
            .init_failed => try w.print(
                "rhc pkg {s}: cannot initialize {s}: {s}\n",
                .{ self.command, self.subject, self.detail },
            ),
            .io_error => {
                if (self.subject.len > 0) {
                    try w.print(
                        "rhc pkg {s}: cannot use package database {s}: {s}\n",
                        .{ self.command, self.subject, self.detail },
                    );
                } else if (self.command.len > 0) {
                    try w.print("rhc pkg {s}: {s}\n", .{ self.command, self.detail });
                } else {
                    try w.print("rhc pkg: {s}\n", .{self.detail});
                }
            },
        }
    }
};

/// Map low-level I/O errors to stable user-facing text without exposing
/// internal Zig error names.
fn stableErrorMessage(e: anyerror) []const u8 {
    return switch (e) {
        error.FileNotFound => "file not found",
        error.NotDir => "not a directory",
        error.IsDir => "is a directory",
        error.AccessDenied, error.PermissionDenied => "permission denied",
        error.PathAlreadyExists => "path already exists",
        error.NoSpaceLeft => "no space left on device",
        error.ReadOnlyFileSystem => "read-only file system",
        error.NameTooLong => "file name too long",
        error.SymLinkLoop => "symbolic link loop",
        error.ProcessFdQuotaExceeded, error.SystemFdQuotaExceeded => "too many open files",
        error.SystemResources => "system resources exhausted",
        error.FileBusy => "file is busy",
        error.InputOutput => "input/output error",
        error.WouldBlock => "operation would block",
        error.OutOfMemory => "out of memory",
        else => "input/output error",
    };
}

fn knownErrorKind(e: anyerror) ?DiagKind {
    return switch (e) {
        error.GlobalDbUnavailable => .global_db_unavailable,
        error.HomeDirectoryUnset => .home_unset,
        error.DbNotFound => .db_not_found,
        error.DbNotDirectory => .db_not_directory,
        error.DbNotEmpty => .db_not_empty,
        error.DuplicatePackage => .duplicate_package,
        error.InvalidSeparator => .invalid_separator,
        error.IpiMissingName => .ipi_missing_name,
        error.IpiMissingVersion => .ipi_missing_version,
        error.IpiInvalidId => .ipi_invalid_id,
        error.IpiInvalidKey => .ipi_invalid_key,
        error.IpiInvalidExposed => .ipi_invalid_exposed,
        error.IpiInvalidAbi => .ipi_invalid_abi,
        error.IpiInvalidName => .ipi_invalid_name,
        error.IpiInvalidVersion => .ipi_invalid_version,
        error.IpiInvalidModule => .ipi_invalid_module,
        error.IpiInvalidDepends => .ipi_invalid_depends,
        error.IpiMalformedLine => .ipi_malformed_line,
        error.InvalidConfFile => .invalid_conf_file,
        error.InvalidPackageDescriptor => .invalid_package_descriptor,
        else => null,
    };
}

pub fn errorDiagnostic(command: []const u8, subject: []const u8, e: anyerror) Diagnostic {
    if (knownErrorKind(e)) |kind| {
        return .{ .kind = kind, .command = command, .subject = subject };
    }
    return .{
        .kind = .io_error,
        .command = command,
        .subject = subject,
        .detail = stableErrorMessage(e),
    };
}

// ── Formatting and parsing IPI text ──────────────────────────────────────────

fn freeStringList(alloc: std.mem.Allocator, list: []const []const u8) void {
    for (list) |s| alloc.free(s);
    alloc.free(list);
}

fn tokenNeedsQuoting(token: []const u8) bool {
    if (token.len == 0) return true;
    for (token) |c| {
        if (c <= 0x20 or c == 0x7f or c == '"' or c == '\\' or c == ',') return true;
    }
    return false;
}

/// Emit a token using Cabal `showToken`-style quoting and escapes.
///
/// Hex escapes in Haskell/Cabal string literals consume all following hex
/// digits, so `\xHH` is followed by the empty escape `\&` whenever the next
/// token byte is a hex digit (`\x01c` would otherwise decode as 0x1C).
fn writeQuotedToken(w: *Io.Writer, token: []const u8) !void {
    if (!tokenNeedsQuoting(token)) {
        try w.writeAll(token);
        return;
    }
    try w.writeByte('"');
    const hex = "0123456789abcdef";
    for (token, 0..) |c, idx| {
        switch (c) {
            '"' => try w.writeAll("\\\""),
            '\\' => try w.writeAll("\\\\"),
            '\n' => try w.writeAll("\\n"),
            '\r' => try w.writeAll("\\r"),
            '\t' => try w.writeAll("\\t"),
            else => {
                if (c < 0x20 or c == 0x7f) {
                    try w.writeAll("\\x");
                    try w.writeByte(hex[c >> 4]);
                    try w.writeByte(hex[c & 0x0f]);
                    if (idx + 1 < token.len and hexValue(token[idx + 1]) != null) {
                        try w.writeAll("\\&");
                    }
                } else {
                    try w.writeByte(c);
                }
            },
        }
    }
    try w.writeByte('"');
}

fn writeListField(w: *Io.Writer, field_name: []const u8, items: []const []const u8) !void {
    if (items.len == 0) return;
    try w.print("{s}:", .{field_name});
    for (items) |item| {
        try w.writeByte(' ');
        try writeQuotedToken(w, item);
    }
    try w.writeAll("\n");
}

/// Format an IPI as Cabal-compatible field text ending in a newline.
/// The caller owns the returned slice.
pub fn formatIpi(alloc: std.mem.Allocator, ipi: Ipi) ![]u8 {
    if (!validUnitId(ipi.name)) return error.IpiInvalidName;
    if (!validUnitId(ipi.version)) return error.IpiInvalidVersion;
    if (!validUnitId(ipi.id)) return error.IpiInvalidId;
    if (ipi.key) |k| if (!validUnitId(k)) return error.IpiInvalidKey;
    if (ipi.abi) |a| if (!allAsciiAlnum(a)) return error.IpiInvalidAbi;
    for (ipi.exposed_modules) |m| if (!validModuleName(m)) return error.IpiInvalidModule;
    for (ipi.depends) |d| if (!validUnitId(d)) return error.IpiInvalidDepends;

    var out: std.Io.Writer.Allocating = .init(alloc);
    defer out.deinit();
    const w = &out.writer;

    try w.print("name: {s}\n", .{ipi.name});
    try w.print("version: {s}\n", .{ipi.version});
    try w.print("id: {s}\n", .{ipi.id});
    if (ipi.key) |k| try w.print("key: {s}\n", .{k});
    if (ipi.abi) |a| try w.print("abi: {s}\n", .{a});
    try w.print("exposed: {s}\n", .{if (ipi.exposed) "True" else "False"});
    try writeListField(w, "exposed-modules", ipi.exposed_modules);
    try writeListField(w, "depends", ipi.depends);
    try writeListField(w, "import-dirs", ipi.import_dirs);
    try writeListField(w, "library-dirs", ipi.library_dirs);

    return try out.toOwnedSlice();
}

fn validUnitId(id: []const u8) bool {
    if (id.len == 0) return false;
    if (std.mem.eql(u8, id, ".") or std.mem.eql(u8, id, "..")) return false;
    for (id) |c| {
        if (!(std.ascii.isAlphanumeric(c) or c == '-' or c == '_' or c == '.' or c == '+')) return false;
    }
    return true;
}

fn allAsciiAlnum(s: []const u8) bool {
    if (s.len == 0) return false;
    for (s) |c| {
        if (!std.ascii.isAlphanumeric(c)) return false;
    }
    return true;
}

/// Validate a Haskell module name (dotted segments of identifier characters).
fn validModuleName(name: []const u8) bool {
    if (name.len == 0) return false;
    if (name[0] == '.' or name[name.len - 1] == '.') return false;
    var prev_dot = false;
    for (name) |c| {
        const ok = std.ascii.isAlphanumeric(c) or c == '_' or c == '\'' or c == '.';
        if (!ok) return false;
        if (c == '.') {
            if (prev_dot) return false;
            prev_dot = true;
        } else {
            prev_dot = false;
        }
    }
    return true;
}

fn hexValue(c: u8) ?u8 {
    return switch (c) {
        '0'...'9' => c - '0',
        'a'...'f' => c - 'a' + 10,
        'A'...'F' => c - 'A' + 10,
        else => null,
    };
}

fn unquoteScalar(value: []const u8) []const u8 {
    if (value.len >= 2 and value[0] == '"' and value[value.len - 1] == '"') {
        return value[1 .. value.len - 1];
    }
    return value;
}

const ParseField = enum {
    name,
    version,
    id,
    key,
    abi,
    exposed,
    exposed_modules,
    depends,
    import_dirs,
    library_dirs,
    ignored,
};

fn classifyField(name: []const u8) ParseField {
    if (std.ascii.eqlIgnoreCase(name, "name")) return .name;
    if (std.ascii.eqlIgnoreCase(name, "version")) return .version;
    if (std.ascii.eqlIgnoreCase(name, "id")) return .id;
    if (std.ascii.eqlIgnoreCase(name, "key")) return .key;
    if (std.ascii.eqlIgnoreCase(name, "abi")) return .abi;
    if (std.ascii.eqlIgnoreCase(name, "exposed")) return .exposed;
    if (std.ascii.eqlIgnoreCase(name, "exposed-modules")) return .exposed_modules;
    if (std.ascii.eqlIgnoreCase(name, "depends")) return .depends;
    if (std.ascii.eqlIgnoreCase(name, "import-dirs")) return .import_dirs;
    if (std.ascii.eqlIgnoreCase(name, "library-dirs")) return .library_dirs;
    return .ignored;
}

fn isTokenSeparator(c: u8) bool {
    return std.ascii.isWhitespace(c) or c == ',';
}

fn appendCodepoint(
    token: *std.ArrayListUnmanaged(u8),
    alloc: std.mem.Allocator,
    cp: u32,
) !void {
    if (cp <= 0x7f) {
        try token.append(alloc, @intCast(cp));
    } else if (cp <= 0x7ff) {
        try token.append(alloc, @intCast(0xc0 | (cp >> 6)));
        try token.append(alloc, @intCast(0x80 | (cp & 0x3f)));
    } else if (cp <= 0xffff) {
        try token.append(alloc, @intCast(0xe0 | (cp >> 12)));
        try token.append(alloc, @intCast(0x80 | ((cp >> 6) & 0x3f)));
        try token.append(alloc, @intCast(0x80 | (cp & 0x3f)));
    } else {
        try token.append(alloc, @intCast(0xf0 | (cp >> 18)));
        try token.append(alloc, @intCast(0x80 | ((cp >> 12) & 0x3f)));
        try token.append(alloc, @intCast(0x80 | ((cp >> 6) & 0x3f)));
        try token.append(alloc, @intCast(0x80 | (cp & 0x3f)));
    }
}

fn consumeEscapedNumber(
    raw: []const u8,
    start: usize,
    base: u32,
) !struct { value: u32, next: usize } {
    if (start >= raw.len) return error.IpiMalformedLine;
    var value: u32 = 0;
    var count: usize = 0;
    var j = start;
    while (j < raw.len) : (j += 1) {
        const digit: u8 = switch (base) {
            16 => hexValue(raw[j]) orelse break,
            8 => if (raw[j] >= '0' and raw[j] <= '7') raw[j] - '0' else break,
            10 => if (raw[j] >= '0' and raw[j] <= '9') raw[j] - '0' else break,
            else => unreachable,
        };
        if (value > 0x10ffff / base) return error.IpiMalformedLine;
        value = value * base + digit;
        if (value > 0x10ffff) return error.IpiMalformedLine;
        count += 1;
    }
    if (count == 0) return error.IpiMalformedLine;
    return .{ .value = value, .next = j };
}

const AsciiEscape = struct { name: []const u8, value: u8 };
const ascii_escapes = [_]AsciiEscape{
    .{ .name = "NUL", .value = 0 },  .{ .name = "SOH", .value = 1 },
    .{ .name = "STX", .value = 2 },  .{ .name = "ETX", .value = 3 },
    .{ .name = "EOT", .value = 4 },  .{ .name = "ENQ", .value = 5 },
    .{ .name = "ACK", .value = 6 },  .{ .name = "BEL", .value = 7 },
    .{ .name = "BS", .value = 8 },   .{ .name = "HT", .value = 9 },
    .{ .name = "LF", .value = 10 },  .{ .name = "VT", .value = 11 },
    .{ .name = "FF", .value = 12 },  .{ .name = "CR", .value = 13 },
    .{ .name = "SO", .value = 14 },  .{ .name = "SI", .value = 15 },
    .{ .name = "DLE", .value = 16 }, .{ .name = "DC1", .value = 17 },
    .{ .name = "DC2", .value = 18 }, .{ .name = "DC3", .value = 19 },
    .{ .name = "DC4", .value = 20 }, .{ .name = "NAK", .value = 21 },
    .{ .name = "SYN", .value = 22 }, .{ .name = "ETB", .value = 23 },
    .{ .name = "CAN", .value = 24 }, .{ .name = "EM", .value = 25 },
    .{ .name = "SUB", .value = 26 }, .{ .name = "ESC", .value = 27 },
    .{ .name = "FS", .value = 28 },  .{ .name = "GS", .value = 29 },
    .{ .name = "RS", .value = 30 },  .{ .name = "US", .value = 31 },
    .{ .name = "SP", .value = 32 },  .{ .name = "DEL", .value = 127 },
};

fn asciiEscapeValue(name: []const u8) ?u8 {
    for (ascii_escapes) |entry| {
        if (std.mem.eql(u8, entry.name, name)) return entry.value;
    }
    return null;
}

/// Parse a whitespace/comma-separated list of Cabal tokens.
///
/// Quoted tokens use Haskell string-literal escapes (`\n`, `\r`, `\t`,
/// `\a`, `\b`, `\f`, `\v`, `\\`, `\"`, `\'`, `\&` empty, numeric
/// `\xHH...`/`\oOO...`/decimal escapes, `\^X` controls and ASCII names
/// such as `\NUL`).  Numeric escapes consume all following digits in their
/// radix, matching Haskell/Cabal, and encode the code point as UTF-8.
/// Unquoted tokens preserve raw `"` and `\` bytes, matching Cabal's parser
/// and emitter for dump output.
fn parseTokenList(alloc: std.mem.Allocator, raw: []const u8) ![]const []const u8 {
    var list: std.ArrayListUnmanaged([]const u8) = .empty;
    errdefer {
        for (list.items) |s| alloc.free(s);
        list.deinit(alloc);
    }

    var i: usize = 0;
    while (i < raw.len) {
        while (i < raw.len and isTokenSeparator(raw[i])) i += 1;
        if (i >= raw.len) break;

        var token: std.ArrayListUnmanaged(u8) = .empty;
        errdefer token.deinit(alloc);

        if (raw[i] == '"') {
            i += 1;
            var closed = false;
            while (i < raw.len) {
                const c = raw[i];
                if (c == '"') {
                    i += 1;
                    closed = true;
                    break;
                }
                if (c == '\\') {
                    i += 1;
                    if (i >= raw.len) return error.IpiMalformedLine;
                    const esc = raw[i];
                    switch (esc) {
                        '&' => {},
                        'n' => try token.append(alloc, '\n'),
                        'r' => try token.append(alloc, '\r'),
                        't' => try token.append(alloc, '\t'),
                        'a' => try token.append(alloc, 0x07),
                        'b' => try token.append(alloc, 0x08),
                        'f' => try token.append(alloc, 0x0c),
                        'v' => try token.append(alloc, 0x0b),
                        '\\' => try token.append(alloc, '\\'),
                        '"' => try token.append(alloc, '"'),
                        '\'' => try token.append(alloc, '\''),
                        'x', 'o', '0'...'9' => {
                            const base: u32 = switch (esc) {
                                'x' => 16,
                                'o' => 8,
                                else => 10,
                            };
                            const start = if (esc == 'x' or esc == 'o') i + 1 else i;
                            const parsed = try consumeEscapedNumber(raw, start, base);
                            try appendCodepoint(&token, alloc, parsed.value);
                            i = parsed.next - 1;
                        },
                        '^' => {
                            if (i + 1 >= raw.len) return error.IpiMalformedLine;
                            i += 1;
                            const ctrl = raw[i];
                            const value: u8 = switch (ctrl) {
                                '@'...'_' => ctrl - '@',
                                '?' => 0x7f,
                                else => return error.IpiMalformedLine,
                            };
                            try appendCodepoint(&token, alloc, value);
                        },
                        'A'...'Z' => {
                            // Cabal/Haskell lex the longest valid ASCII control
                            // mnemonic prefix; trailing uppercase letters are
                            // literal text (e.g. \SOX -> SO + 'X').
                            var j = i;
                            while (j < raw.len and raw[j] >= 'A' and raw[j] <= 'Z') j += 1;
                            const upper_run = raw[i..j];
                            var matched: ?struct { len: usize, value: u8 } = null;
                            var len = @min(upper_run.len, 3);
                            while (len >= 2) : (len -= 1) {
                                if (asciiEscapeValue(upper_run[0..len])) |value| {
                                    matched = .{ .len = len, .value = value };
                                    break;
                                }
                            }
                            const m = matched orelse return error.IpiMalformedLine;
                            try appendCodepoint(&token, alloc, m.value);
                            i = i + m.len - 1;
                        },
                        else => return error.IpiMalformedLine,
                    }
                    i += 1;
                    continue;
                }
                try token.append(alloc, c);
                i += 1;
            }
            if (!closed) return error.IpiMalformedLine;
            if (i < raw.len and !isTokenSeparator(raw[i])) return error.IpiMalformedLine;
        } else {
            while (i < raw.len and !isTokenSeparator(raw[i])) {
                try token.append(alloc, raw[i]);
                i += 1;
            }
        }

        if (token.items.len == 0) {
            token.deinit(alloc);
            continue;
        }
        const owned = try token.toOwnedSlice(alloc);
        list.append(alloc, owned) catch |err| {
            alloc.free(owned);
            return err;
        };
    }
    return try list.toOwnedSlice(alloc);
}

const IpiBuilder = struct {
    alloc: std.mem.Allocator,
    name: ?[]const u8 = null,
    version: ?[]const u8 = null,
    id: ?[]const u8 = null,
    key: ?[]const u8 = null,
    abi: ?[]const u8 = null,
    exposed: bool = false,
    exposed_modules: ?[]const []const u8 = null,
    depends: ?[]const []const u8 = null,
    import_dirs: ?[]const []const u8 = null,
    library_dirs: ?[]const []const u8 = null,

    fn deinit(self: *IpiBuilder) void {
        if (self.name) |s| self.alloc.free(s);
        if (self.version) |s| self.alloc.free(s);
        if (self.id) |s| self.alloc.free(s);
        if (self.key) |s| self.alloc.free(s);
        if (self.abi) |s| self.alloc.free(s);
        if (self.exposed_modules) |l| freeStringList(self.alloc, l);
        if (self.depends) |l| freeStringList(self.alloc, l);
        if (self.import_dirs) |l| freeStringList(self.alloc, l);
        if (self.library_dirs) |l| freeStringList(self.alloc, l);
    }

    fn setScalar(self: *IpiBuilder, slot: *?[]const u8, raw: []const u8) !void {
        const value = unquoteScalar(std.mem.trim(u8, raw, " \t\r\n"));
        const dup = try self.alloc.dupe(u8, value);
        if (slot.*) |old| self.alloc.free(old);
        slot.* = dup;
    }

    /// Monoidal fields accumulate all occurrences (Cabal `monoidalFieldAla`).
    fn appendList(self: *IpiBuilder, slot: *?[]const []const u8, raw: []const u8) !void {
        const fresh = try parseTokenList(self.alloc, std.mem.trim(u8, raw, " \t\r\n"));
        errdefer freeStringList(self.alloc, fresh);

        const old: []const []const u8 = slot.* orelse &.{};
        const merged = try self.alloc.alloc([]const u8, old.len + fresh.len);
        @memcpy(merged[0..old.len], old);
        @memcpy(merged[old.len..], fresh);
        // Containers are freed, but the string slices moved into `merged`.
        self.alloc.free(fresh);
        if (slot.*) |existing| self.alloc.free(existing);
        slot.* = merged;
    }

    fn applyField(self: *IpiBuilder, field: ParseField, raw: []const u8) !void {
        switch (field) {
            .ignored => {},
            .name => try self.setScalar(&self.name, raw),
            .version => try self.setScalar(&self.version, raw),
            .id => try self.setScalar(&self.id, raw),
            .key => try self.setScalar(&self.key, raw),
            .abi => try self.setScalar(&self.abi, raw),
            .exposed => {
                const value = std.mem.trim(u8, raw, " \t\r\n");
                if (std.ascii.eqlIgnoreCase(value, "True")) {
                    self.exposed = true;
                } else if (std.ascii.eqlIgnoreCase(value, "False")) {
                    self.exposed = false;
                } else {
                    return error.IpiInvalidExposed;
                }
            },
            .exposed_modules => try self.appendList(&self.exposed_modules, raw),
            .depends => try self.appendList(&self.depends, raw),
            .import_dirs => try self.appendList(&self.import_dirs, raw),
            .library_dirs => try self.appendList(&self.library_dirs, raw),
        }
    }

    fn toIpi(self: *IpiBuilder) !Ipi {
        const name = self.name orelse return error.IpiMissingName;
        const version = self.version orelse return error.IpiMissingVersion;
        if (!validUnitId(name)) return error.IpiInvalidName;
        if (!validUnitId(version)) return error.IpiInvalidVersion;

        var id_value: []const u8 = undefined;
        var id_from_self = false;
        if (self.id) |raw_id| {
            if (raw_id.len == 0) {
                self.alloc.free(raw_id);
                self.id = null;
                id_value = try std.fmt.allocPrint(self.alloc, "{s}-{s}", .{ name, version });
            } else {
                id_value = raw_id;
                id_from_self = true;
            }
        } else {
            id_value = try std.fmt.allocPrint(self.alloc, "{s}-{s}", .{ name, version });
        }
        errdefer if (!id_from_self) self.alloc.free(id_value);

        if (!validUnitId(id_value)) return error.IpiInvalidId;

        if (self.abi) |a| {
            if (a.len == 0) {
                self.alloc.free(a);
                self.abi = null;
            } else if (!allAsciiAlnum(a)) {
                return error.IpiInvalidAbi;
            }
        }
        if (self.key) |k| {
            if (k.len == 0) {
                self.alloc.free(k);
                self.key = null;
            } else if (!validUnitId(k)) {
                return error.IpiInvalidKey;
            }
        }

        if (self.exposed_modules == null) self.exposed_modules = try self.alloc.alloc([]const u8, 0);
        if (self.depends == null) self.depends = try self.alloc.alloc([]const u8, 0);
        if (self.import_dirs == null) self.import_dirs = try self.alloc.alloc([]const u8, 0);
        if (self.library_dirs == null) self.library_dirs = try self.alloc.alloc([]const u8, 0);

        for (self.exposed_modules.?) |m| if (!validModuleName(m)) return error.IpiInvalidModule;
        for (self.depends.?) |d| if (!validUnitId(d)) return error.IpiInvalidDepends;

        const result = Ipi{
            .name = name,
            .version = version,
            .id = id_value,
            .key = self.key,
            .abi = self.abi,
            .exposed = self.exposed,
            .exposed_modules = self.exposed_modules.?,
            .depends = self.depends.?,
            .import_dirs = self.import_dirs.?,
            .library_dirs = self.library_dirs.?,
        };

        self.name = null;
        self.version = null;
        self.id = null;
        self.key = null;
        self.abi = null;
        self.exposed_modules = null;
        self.depends = null;
        self.import_dirs = null;
        self.library_dirs = null;
        return result;
    }
};

/// Parse a single InstalledPackageInfo text block.
///
/// Missing `id` falls back to the legacy `name-version` UnitId.  Missing
/// optional fields default to Cabal's defaults (`exposed: False`, empty
/// lists).  Unknown fields are ignored.  Allocates all returned strings.
pub fn parseIpi(alloc: std.mem.Allocator, source: []const u8) !Ipi {
    var builder = IpiBuilder{ .alloc = alloc };
    defer builder.deinit();

    var cur_field: ?ParseField = null;
    var cur_buf: std.ArrayListUnmanaged(u8) = .empty;
    defer cur_buf.deinit(alloc);

    var pos: usize = 0;
    while (pos < source.len) {
        const line_start = pos;
        while (pos < source.len and source[pos] != '\n' and source[pos] != '\r') pos += 1;
        const line = source[line_start..pos];
        if (pos < source.len) {
            if (source[pos] == '\r' and pos + 1 < source.len and source[pos + 1] == '\n') {
                pos += 2;
            } else {
                pos += 1;
            }
        }

        if (line.len == 0) continue;

        if (line[0] == ' ' or line[0] == '\t') {
            const trimmed = std.mem.trim(u8, line, " \t");
            if (trimmed.len == 0) continue;
            const field = cur_field orelse return error.IpiMalformedLine;
            if (field == .ignored) continue;
            if (cur_buf.items.len > 0) try cur_buf.append(alloc, ' ');
            try cur_buf.appendSlice(alloc, trimmed);
            continue;
        }

        if (std.mem.startsWith(u8, line, "--")) continue;

        const colon = std.mem.indexOfScalar(u8, line, ':') orelse return error.IpiMalformedLine;
        const field_name = std.mem.trim(u8, line[0..colon], " \t");
        if (field_name.len == 0) return error.IpiMalformedLine;

        if (cur_field) |field| {
            try builder.applyField(field, cur_buf.items);
        }
        cur_buf.clearRetainingCapacity();
        cur_field = classifyField(field_name);
        try cur_buf.appendSlice(alloc, std.mem.trim(u8, line[colon + 1 ..], " \t"));
    }

    if (cur_field) |field| {
        try builder.applyField(field, cur_buf.items);
    }

    return try builder.toIpi();
}

// ── Dump formatting and splitting ────────────────────────────────────────────

const separators = [_][]const u8{ "\n---\n", "\r\n---\r\n", "\r---\r" };

const SepMatch = struct {
    start: usize,
    len: usize,
};

fn findSeparatorFrom(input: []const u8, from: usize) ?SepMatch {
    var best: ?SepMatch = null;
    for (separators) |sep| {
        if (std.mem.indexOfPos(u8, input, from, sep)) |idx| {
            if (best == null or idx < best.?.start) {
                best = .{ .start = idx, .len = sep.len };
            }
        }
    }
    return best;
}

fn findSeparator(input: []const u8) ?SepMatch {
    return findSeparatorFrom(input, 0);
}

fn trimTrailingNewlines(s: []const u8) []const u8 {
    var end = s.len;
    while (end > 0 and (s[end - 1] == '\n' or s[end - 1] == '\r')) end -= 1;
    return s[0..end];
}

fn allWhitespace(s: []const u8) bool {
    for (s) |c| {
        switch (c) {
            ' ', '\t', '\n', '\r' => {},
            else => return false,
        }
    }
    return true;
}

/// Split `dump` output into package blocks using Cabal's exact separator
/// rules (`\n---\n`, `\r\n---\r\n`, `\r---\r`).  Completely empty/whitespace
/// output yields zero blocks.  Returned slices point into `input`; only the
/// outer slice is allocated.
pub fn splitDump(alloc: std.mem.Allocator, input: []const u8) ![]const []const u8 {
    var blocks: std.ArrayListUnmanaged([]const u8) = .empty;
    errdefer blocks.deinit(alloc);

    if (allWhitespace(input)) return try blocks.toOwnedSlice(alloc);

    var pos: usize = 0;
    while (findSeparatorFrom(input, pos)) |m| {
        const block = trimTrailingNewlines(input[pos..m.start]);
        try blocks.append(alloc, block);
        pos = m.start + m.len;
    }
    if (pos < input.len) {
        const block = trimTrailingNewlines(input[pos..]);
        if (block.len > 0 or blocks.items.len == 0) try blocks.append(alloc, block);
    }
    return try blocks.toOwnedSlice(alloc);
}

/// Join IPI blocks with `\n---\n` and a trailing newline.  An empty list
/// formats to the empty string.
pub fn formatDump(alloc: std.mem.Allocator, blocks: []const []const u8) ![]u8 {
    if (blocks.len == 0) return try alloc.dupe(u8, "");

    var out: std.Io.Writer.Allocating = .init(alloc);
    defer out.deinit();
    const w = &out.writer;

    for (blocks, 0..) |raw, i| {
        const block = trimTrailingNewlines(raw);
        if (findSeparator(block) != null) return error.InvalidSeparator;
        if (i > 0) try w.writeAll("\n---\n");
        try w.writeAll(block);
    }
    try w.writeAll("\n");
    return try out.toOwnedSlice();
}

// ── Database operations ──────────────────────────────────────────────────────

fn freeNameList(alloc: std.mem.Allocator, names: []const []const u8) void {
    for (names) |n| alloc.free(n);
    alloc.free(names);
}

const CollectMode = enum { conf_files, directories };

fn collectNames(alloc: std.mem.Allocator, io: Io, dir_path: []const u8, mode: CollectMode) ![]const []const u8 {
    var dir = std.Io.Dir.cwd().openDir(io, dir_path, .{ .iterate = true }) catch |err| switch (err) {
        error.FileNotFound => return error.DbNotFound,
        error.NotDir => return error.DbNotDirectory,
        else => return err,
    };
    defer dir.close(io);

    var names: std.ArrayListUnmanaged([]const u8) = .empty;
    errdefer {
        for (names.items) |n| alloc.free(n);
        names.deinit(alloc);
    }

    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        switch (mode) {
            .conf_files => {
                if (entry.kind != .file) continue;
                if (!std.mem.endsWith(u8, entry.name, ".conf")) continue;
            },
            .directories => {
                if (entry.kind != .directory) continue;
            },
        }
        const dup = try alloc.dupe(u8, entry.name);
        names.append(alloc, dup) catch |err| {
            alloc.free(dup);
            return err;
        };
    }

    std.mem.sort([]const u8, names.items, {}, struct {
        fn lt(_: void, a: []const u8, b: []const u8) bool {
            return std.mem.lessThan(u8, a, b);
        }
    }.lt);

    return try names.toOwnedSlice(alloc);
}

fn ensureDbDir(io: Io, db_path: []const u8) !void {
    var dir = std.Io.Dir.cwd().openDir(io, db_path, .{}) catch |err| switch (err) {
        error.FileNotFound => return error.DbNotFound,
        error.NotDir => return error.DbNotDirectory,
        else => return err,
    };
    dir.close(io);
}

/// Resolve the directory holding `.conf` entries for a database root: use
/// `<db>/package.conf.d` when it exists, otherwise the root itself.  Both
/// `loadDb` and `writeIpi` use this single policy.  Mixed package-layout roots
/// remain a merge policy tracked in:
/// https://github.com/adinapoli/rusholme/issues/1048
fn resolveEntriesDir(alloc: std.mem.Allocator, io: Io, db_path: []const u8) ![]u8 {
    const nested = try std.fs.path.join(alloc, &.{ db_path, "package.conf.d" });
    if (std.Io.Dir.cwd().openDir(io, nested, .{})) |d| {
        d.close(io);
        return nested;
    } else |err| switch (err) {
        error.FileNotFound => {
            alloc.free(nested);
            return try alloc.dupe(u8, db_path);
        },
        error.NotDir => {
            alloc.free(nested);
            return error.DbNotDirectory;
        },
        else => {
            alloc.free(nested);
            return err;
        },
    }
}

/// Free blocks returned by `loadDb`.
pub fn freeBlocks(alloc: std.mem.Allocator, blocks: []const []const u8) void {
    for (blocks) |b| alloc.free(b);
    alloc.free(blocks);
}

fn formatEntryAsIpi(alloc: std.mem.Allocator, entry: store.Entry) ![]u8 {
    if (!validUnitId(entry.name)) return error.IpiInvalidName;
    if (!validUnitId(entry.version)) return error.IpiInvalidVersion;
    // Legacy id/key mapping cannot represent multi-instance packages; tracked in:
    // https://github.com/adinapoli/rusholme/issues/1047
    const id = try std.fmt.allocPrint(alloc, "{s}-{s}", .{ entry.name, entry.version });
    defer alloc.free(id);
    if (!validUnitId(id)) return error.IpiInvalidId;

    const dirs = [_][]const u8{entry.install_path};
    const ipi = Ipi{
        .name = entry.name,
        .version = entry.version,
        .id = id,
        .key = id,
        .abi = if (entry.hash.len > 0) entry.hash else null,
        .exposed = true,
        .exposed_modules = entry.exposed_modules,
        .depends = entry.depends,
        .import_dirs = dirs[0..],
        .library_dirs = dirs[0..],
    };
    return try formatIpi(alloc, ipi);
}

fn formatDescriptorAsIpi(alloc: std.mem.Allocator, desc: descriptor.PackageDescriptor, install_path: []const u8) ![]u8 {
    if (!validUnitId(desc.name)) return error.IpiInvalidName;
    if (!validUnitId(desc.version)) return error.IpiInvalidVersion;
    // Legacy id/key mapping cannot represent multi-instance packages; tracked in:
    // https://github.com/adinapoli/rusholme/issues/1047
    const id = try std.fmt.allocPrint(alloc, "{s}-{s}", .{ desc.name, desc.version });
    defer alloc.free(id);
    if (!validUnitId(id)) return error.IpiInvalidId;

    const dirs = [_][]const u8{install_path};
    const ipi = Ipi{
        .name = desc.name,
        .version = desc.version,
        .id = id,
        .key = id,
        .exposed = true,
        .exposed_modules = desc.exposed_modules,
        .depends = desc.depends,
        .import_dirs = dirs[0..],
        .library_dirs = dirs[0..],
    };
    return try formatIpi(alloc, ipi);
}

const LoadFailure = struct {
    kind: ?DiagKind = null,
    path: ?[]const u8 = null,

    fn deinit(self: *LoadFailure, alloc: std.mem.Allocator) void {
        if (self.path) |p| alloc.free(p);
        self.* = .{};
    }

    fn record(self: *LoadFailure, alloc: std.mem.Allocator, kind: DiagKind, path: []const u8) !void {
        const owned = try alloc.dupe(u8, path);
        if (self.path) |old| alloc.free(old);
        self.kind = kind;
        self.path = owned;
    }
};

fn recordLoadFailure(
    failure: ?*LoadFailure,
    alloc: std.mem.Allocator,
    kind: DiagKind,
    path: []const u8,
) !void {
    if (failure) |f| try f.record(alloc, kind, path);
}

/// Load a package database into IPI text blocks sorted by filename / id.
///
/// Missing DBs return `error.DbNotFound` unless `missing_is_empty` is true
/// (used for `--user`).  Each JSON store `.conf` and package-layout
/// descriptor is synthesized; GHC-text `.conf` files are validated and
/// echoed raw.
pub fn loadDb(
    alloc: std.mem.Allocator,
    io: Io,
    db_path: []const u8,
    missing_is_empty: bool,
) ![]const []const u8 {
    return loadDbInner(alloc, io, db_path, missing_is_empty, null);
}

fn loadDbInner(
    alloc: std.mem.Allocator,
    io: Io,
    db_path: []const u8,
    missing_is_empty: bool,
    failure: ?*LoadFailure,
) ![]const []const u8 {
    var root_dir = std.Io.Dir.cwd().openDir(io, db_path, .{ .iterate = true }) catch |err| switch (err) {
        error.FileNotFound => {
            if (missing_is_empty) return try alloc.alloc([]const u8, 0);
            return error.DbNotFound;
        },
        error.NotDir => return error.DbNotDirectory,
        else => return err,
    };
    root_dir.close(io);

    const entries_dir = try resolveEntriesDir(alloc, io, db_path);
    defer alloc.free(entries_dir);

    var blocks: std.ArrayListUnmanaged([]const u8) = .empty;
    errdefer {
        for (blocks.items) |b| alloc.free(b);
        blocks.deinit(alloc);
    }

    const conf_names = try collectNames(alloc, io, entries_dir, .conf_files);
    defer freeNameList(alloc, conf_names);

    for (conf_names) |name| {
        const full_path = try std.fs.path.join(alloc, &.{ entries_dir, name });
        defer alloc.free(full_path);

        const content = std.Io.Dir.readFileAlloc(.cwd(), io, full_path, alloc, .limited(1024 * 1024)) catch |err| {
            if (err == error.OutOfMemory) return err;
            try recordLoadFailure(failure, alloc, .io_error, full_path);
            return err;
        };
        defer alloc.free(content);

        const trimmed_left = std.mem.trimStart(u8, content, " \t\r\n");
        const block: []const u8 = if (trimmed_left.len > 0 and trimmed_left[0] == '{') blk: {
            var entry = store.parseConfFile(alloc, io, full_path) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => {
                    try recordLoadFailure(failure, alloc, .invalid_conf_file, full_path);
                    return error.InvalidConfFile;
                },
            };
            defer entry.deinit(alloc);
            break :blk formatEntryAsIpi(alloc, entry) catch |err| {
                if (err == error.OutOfMemory) return err;
                try recordLoadFailure(failure, alloc, .invalid_conf_file, full_path);
                return err;
            };
        } else blk: {
            var ipi = parseIpi(alloc, content) catch |err| {
                if (err == error.OutOfMemory) return err;
                try recordLoadFailure(failure, alloc, .invalid_conf_file, full_path);
                return err;
            };
            ipi.deinit(alloc);
            if (findSeparator(content) != null) {
                try recordLoadFailure(failure, alloc, .invalid_conf_file, full_path);
                return error.InvalidSeparator;
            }
            break :blk try alloc.dupe(u8, trimTrailingNewlines(content));
        };
        blocks.append(alloc, block) catch |err| {
            alloc.free(block);
            return err;
        };
    }

    // Package-layout descriptors (#837) are merged with `.conf` entries so a
    // write to a package-layout root does not shadow existing descriptors.
    // The long-term mixed-root policy is tracked in:
    // https://github.com/adinapoli/rusholme/issues/1048
    const dir_names = try collectNames(alloc, io, db_path, .directories);
    defer freeNameList(alloc, dir_names);

    for (dir_names) |dir_name| {
        const desc_filename = try std.fmt.allocPrint(alloc, "{s}.rhc-pkg", .{dir_name});
        defer alloc.free(desc_filename);
        const desc_path = try std.fs.path.join(alloc, &.{ db_path, dir_name, desc_filename });
        defer alloc.free(desc_path);

        const content = std.Io.Dir.readFileAlloc(.cwd(), io, desc_path, alloc, .limited(1024 * 1024)) catch |err| switch (err) {
            error.FileNotFound => continue,
            error.OutOfMemory => return err,
            else => {
                try recordLoadFailure(failure, alloc, .io_error, desc_path);
                return err;
            },
        };
        defer alloc.free(content);

        const desc = descriptor.parse(alloc, content) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => {
                try recordLoadFailure(failure, alloc, .invalid_package_descriptor, desc_path);
                return error.InvalidPackageDescriptor;
            },
        };
        defer desc.deinit(alloc);

        const install_path = try std.fs.path.join(alloc, &.{ db_path, dir_name });
        defer alloc.free(install_path);

        const block = formatDescriptorAsIpi(alloc, desc, install_path) catch |err| {
            if (err == error.OutOfMemory) return err;
            try recordLoadFailure(failure, alloc, .invalid_package_descriptor, desc_path);
            return err;
        };
        blocks.append(alloc, block) catch |err| {
            alloc.free(block);
            return err;
        };
    }

    return try blocks.toOwnedSlice(alloc);
}

/// Create a package database directory.
///
/// Idempotent only when the directory already exists and is empty; errors
/// for a non-empty directory or a non-directory path.
pub fn initDb(io: Io, path: []const u8) !void {
    var dir = std.Io.Dir.cwd().openDir(io, path, .{ .iterate = true }) catch |err| switch (err) {
        error.FileNotFound => {
            try std.Io.Dir.cwd().createDirPath(io, path);
            return;
        },
        error.NotDir => return error.DbNotDirectory,
        else => return err,
    };
    defer dir.close(io);

    var it = dir.iterate();
    if (try it.next(io)) |_| return error.DbNotEmpty;
}

/// Write an incoming IPI into `<entries-dir>/<id>.conf`.
///
/// `register` fails with `DuplicatePackage` if the entry already exists;
/// `update` overwrites it.  The raw input text is preserved (trailing
/// newline normalized) so unknown Cabal fields round-trip.  Writes go through
/// a temporary file and atomic link/replace.  Cross-process locking remains
/// tracked in: https://github.com/adinapoli/rusholme/issues/1047
pub fn writeIpi(
    alloc: std.mem.Allocator,
    io: Io,
    db_path: []const u8,
    input: []const u8,
    mode: WriteMode,
) !void {
    if (findSeparator(input) != null) return error.InvalidSeparator;

    var ipi = try parseIpi(alloc, input);
    defer ipi.deinit(alloc);
    if (!validUnitId(ipi.id)) return error.IpiInvalidId;

    try ensureDbDir(io, db_path);
    const entries_dir = try resolveEntriesDir(alloc, io, db_path);
    defer alloc.free(entries_dir);

    const filename = try std.fmt.allocPrint(alloc, "{s}.conf", .{ipi.id});
    defer alloc.free(filename);
    const conf_path = try std.fs.path.join(alloc, &.{ entries_dir, filename });
    defer alloc.free(conf_path);

    var atomic = try std.Io.Dir.createFileAtomic(.cwd(), io, conf_path, .{
        .replace = mode == .update,
    });
    defer atomic.deinit(io);

    const body = trimTrailingNewlines(input);
    try atomic.file.writeStreamingAll(io, body);
    try atomic.file.writeStreamingAll(io, "\n");

    switch (mode) {
        .update => try atomic.replace(io),
        .register => atomic.link(io) catch |err| switch (err) {
            error.PathAlreadyExists => return error.DuplicatePackage,
            else => return err,
        },
    }
}

// ── CLI scanning and execution ───────────────────────────────────────────────

const InputCommand = struct {
    selector: Selector,
    input_path: []const u8,
};

const Command = union(enum) {
    dump: Selector,
    init: []const u8,
    update: InputCommand,
    register: InputCommand,
    recache: Selector,
};

fn commandName(cmd: Command) []const u8 {
    return switch (cmd) {
        .dump => "dump",
        .init => "init",
        .update => "update",
        .register => "register",
        .recache => "recache",
    };
}

fn isVerboseFlag(arg: []const u8) bool {
    if (arg.len < 2 or arg[0] != '-' or arg[1] != 'v') return false;
    for (arg[2..]) |c| {
        if (!std.ascii.isDigit(c)) return false;
    }
    return true;
}

/// Whether `name` is one of the GHC/Cabal protocol subcommands handled by `run`.
pub fn isProtocolCommand(name: []const u8) bool {
    return std.mem.eql(u8, name, "init") or
        std.mem.eql(u8, name, "dump") or
        std.mem.eql(u8, name, "update") or
        std.mem.eql(u8, name, "register") or
        std.mem.eql(u8, name, "recache");
}

fn isGlobalProtocolFlag(arg: []const u8) bool {
    return std.mem.eql(u8, arg, "--global") or
        std.mem.eql(u8, arg, "--user") or
        std.mem.eql(u8, arg, "--no-user-package-db") or
        std.mem.eql(u8, arg, "--enable-multi-instance") or
        std.mem.eql(u8, arg, "--force-files");
}

/// Find the subcommand index, allowing GHC-pkg global flags before it.
/// Returns null when no command token is found or an unrecognized option
/// precedes the command.
pub fn findCommandIndex(args: []const []const u8) ?usize {
    var i: usize = 0;
    while (i < args.len) {
        const arg = args[i];
        if (isVerboseFlag(arg) or isGlobalProtocolFlag(arg) or
            std.mem.startsWith(u8, arg, "--package-db="))
        {
            i += 1;
            continue;
        }
        if (std.mem.eql(u8, arg, "--package-db")) {
            if (i + 1 >= args.len) return null;
            i += 2;
            continue;
        }
        if (arg.len > 0 and arg[0] == '-') return null;
        return i;
    }
    return null;
}

fn failParse(err: *Io.Writer, diag: Diagnostic) !?Command {
    try diag.write(err);
    return null;
}

fn parseInitArgs(rest: []const []const u8, err: *Io.Writer) !?Command {
    var path: ?[]const u8 = null;
    var i: usize = 0;
    while (i < rest.len) : (i += 1) {
        const arg = rest[i];
        if (isVerboseFlag(arg)) continue;
        if (std.mem.startsWith(u8, arg, "--package-db=")) {
            const p = arg["--package-db=".len..];
            if (p.len == 0) return failParse(err, .{ .kind = .missing_path, .command = "init" });
            if (path != null) return failParse(err, .{ .kind = .multiple_paths, .command = "init" });
            path = p;
            continue;
        }
        if (std.mem.eql(u8, arg, "--package-db")) {
            if (i + 1 >= rest.len) return failParse(err, .{ .kind = .missing_path, .command = "init" });
            i += 1;
            if (path != null) return failParse(err, .{ .kind = .multiple_paths, .command = "init" });
            path = rest[i];
            continue;
        }
        if (arg.len > 0 and arg[0] == '-') {
            return failParse(err, .{ .kind = .unknown_option, .command = "init", .subject = arg });
        }
        if (path != null) return failParse(err, .{ .kind = .multiple_paths, .command = "init" });
        path = arg;
    }
    if (path == null or path.?.len == 0) {
        return failParse(err, .{ .kind = .missing_db_path, .command = "init" });
    }
    return Command{ .init = path.? };
}

fn parseDbCommandArgs(cmd: []const u8, rest: []const []const u8, err: *Io.Writer) !?Command {
    const wants_input = std.mem.eql(u8, cmd, "update") or std.mem.eql(u8, cmd, "register");
    var selector: ?Selector = null;
    var positional: ?[]const u8 = null;

    var i: usize = 0;
    while (i < rest.len) : (i += 1) {
        const arg = rest[i];
        if (isVerboseFlag(arg)) continue;
        if (std.mem.eql(u8, arg, "--global")) {
            selector = .global;
            continue;
        }
        if (std.mem.eql(u8, arg, "--user")) {
            selector = .user;
            continue;
        }
        if (std.mem.eql(u8, arg, "--no-user-package-db") or
            std.mem.eql(u8, arg, "--enable-multi-instance") or
            std.mem.eql(u8, arg, "--force-files"))
        {
            continue;
        }
        if (std.mem.startsWith(u8, arg, "--package-db=")) {
            const p = arg["--package-db=".len..];
            if (p.len == 0) return failParse(err, .{ .kind = .missing_path, .command = cmd });
            selector = .{ .explicit = p };
            continue;
        }
        if (std.mem.eql(u8, arg, "--package-db")) {
            if (i + 1 >= rest.len) return failParse(err, .{ .kind = .missing_path, .command = cmd });
            i += 1;
            selector = .{ .explicit = rest[i] };
            continue;
        }
        if (arg.len > 0 and arg[0] == '-') {
            if (std.mem.eql(u8, arg, "-") and wants_input) {
                if (positional != null) return failParse(err, .{ .kind = .too_many_args, .command = cmd });
                positional = arg;
                continue;
            }
            return failParse(err, .{ .kind = .unknown_option, .command = cmd, .subject = arg });
        }
        if (!wants_input) {
            return failParse(err, .{ .kind = .unexpected_argument, .command = cmd, .subject = arg });
        }
        if (positional != null) return failParse(err, .{ .kind = .too_many_args, .command = cmd });
        positional = arg;
    }

    if (selector == null) {
        return failParse(err, .{ .kind = .missing_selector, .command = cmd });
    }

    if (wants_input) {
        const input_path = positional orelse return failParse(err, .{ .kind = .missing_input, .command = cmd });
        const ic = InputCommand{ .selector = selector.?, .input_path = input_path };
        if (std.mem.eql(u8, cmd, "update")) return Command{ .update = ic };
        return Command{ .register = ic };
    }

    if (std.mem.eql(u8, cmd, "dump")) return Command{ .dump = selector.? };
    return Command{ .recache = selector.? };
}

fn parseArgs(alloc: std.mem.Allocator, args: []const []const u8, err: *Io.Writer) !?Command {
    if (args.len == 0) {
        return failParse(err, .{ .kind = .missing_subcommand });
    }
    const cmd_index = findCommandIndex(args) orelse {
        const first = args[0];
        if (isVerboseFlag(first) or isGlobalProtocolFlag(first) or
            std.mem.startsWith(u8, first, "--package-db=") or
            std.mem.eql(u8, first, "--package-db"))
        {
            return failParse(err, .{ .kind = .missing_subcommand });
        }
        return failParse(err, .{ .kind = .unknown_subcommand, .subject = first });
    };
    const cmd = args[cmd_index];
    if (!isProtocolCommand(cmd)) {
        return failParse(err, .{ .kind = .unknown_subcommand, .subject = cmd });
    }
    if (cmd_index == 0) {
        const rest = args[1..];
        if (std.mem.eql(u8, cmd, "init")) return try parseInitArgs(rest, err);
        return try parseDbCommandArgs(cmd, rest, err);
    }

    // Flags may precede the subcommand (ghc-pkg accepts both positions);
    // reorder so command-specific parsers see them after the command.
    const rest = try alloc.alloc([]const u8, args.len - 1);
    defer alloc.free(rest);
    @memcpy(rest[0..cmd_index], args[0..cmd_index]);
    @memcpy(rest[cmd_index..], args[cmd_index + 1 ..]);
    if (std.mem.eql(u8, cmd, "init")) return try parseInitArgs(rest, err);
    return try parseDbCommandArgs(cmd, rest, err);
}

fn isUserSelector(selector: Selector) bool {
    return switch (selector) {
        .user => true,
        .global, .explicit => false,
    };
}

fn resolveSelectorPath(alloc: std.mem.Allocator, selector: Selector, ctx: Context) ![]const u8 {
    return switch (selector) {
        .explicit => |p| try alloc.dupe(u8, p),
        .global => blk: {
            const g = ctx.global_db orelse return error.GlobalDbUnavailable;
            if (g.len == 0) return error.GlobalDbUnavailable;
            break :blk try alloc.dupe(u8, g);
        },
        .user => blk: {
            if (ctx.user_db) |u| break :blk try alloc.dupe(u8, u);
            const root = try store.defaultPath(alloc);
            defer alloc.free(root);
            break :blk try std.fs.path.join(alloc, &.{ root, "package.conf.d" });
        },
    };
}

fn readStdinAll(alloc: std.mem.Allocator, io: Io) ![]u8 {
    var stdin_buf: [4096]u8 = undefined;
    var rdr = File.stdin().reader(io, &stdin_buf);
    return try rdr.interface.allocRemaining(alloc, .limited(4 * 1024 * 1024));
}

fn reportError(err: *Io.Writer, command: []const u8, subject: []const u8, e: anyerror) error{Reported} {
    const diag = errorDiagnostic(command, subject, e);
    diag.write(err) catch {};
    return error.Reported;
}

fn executeWrite(
    alloc: std.mem.Allocator,
    io: Io,
    c: InputCommand,
    ctx: Context,
    mode: WriteMode,
    err: *Io.Writer,
) anyerror!void {
    const cmd_name: []const u8 = switch (mode) {
        .update => "update",
        .register => "register",
    };

    const path = resolveSelectorPath(alloc, c.selector, ctx) catch |e| {
        return reportError(err, cmd_name, "", e);
    };
    defer alloc.free(path);

    const input = blk: {
        if (std.mem.eql(u8, c.input_path, "-")) {
            switch (ctx.stdin) {
                .data => |data| break :blk try alloc.dupe(u8, data),
                .inherit => break :blk readStdinAll(alloc, io) catch |e| {
                    const diag = Diagnostic{
                        .kind = .stdin_read_failed,
                        .command = cmd_name,
                        .detail = stableErrorMessage(e),
                    };
                    try diag.write(err);
                    return error.Reported;
                },
            }
        }
        break :blk std.Io.Dir.readFileAlloc(.cwd(), io, c.input_path, alloc, .limited(4 * 1024 * 1024)) catch |e| {
            const diag = Diagnostic{
                .kind = .input_read_failed,
                .command = cmd_name,
                .subject = c.input_path,
                .detail = stableErrorMessage(e),
            };
            try diag.write(err);
            return error.Reported;
        };
    };
    defer alloc.free(input);

    writeIpi(alloc, io, path, input, mode) catch |e| {
        return reportError(err, cmd_name, path, e);
    };
}

fn executeCommand(
    alloc: std.mem.Allocator,
    io: Io,
    cmd: Command,
    ctx: Context,
    out: *Io.Writer,
    err: *Io.Writer,
) anyerror!void {
    switch (cmd) {
        .dump => |selector| {
            const path = resolveSelectorPath(alloc, selector, ctx) catch |e| {
                return reportError(err, "dump", "", e);
            };
            defer alloc.free(path);

            var failure: LoadFailure = .{};
            defer failure.deinit(alloc);
            const blocks = loadDbInner(alloc, io, path, isUserSelector(selector), &failure) catch |e| {
                if (e == error.OutOfMemory) return e;
                if (failure.kind) |kind| {
                    const subject = failure.path orelse path;
                    const diag: Diagnostic = if (kind == .io_error)
                        errorDiagnostic("dump", subject, e)
                    else
                        .{ .kind = kind, .command = "dump", .subject = subject };
                    try diag.write(err);
                    return error.Reported;
                }
                return reportError(err, "dump", path, e);
            };
            defer freeBlocks(alloc, blocks);

            const formatted = formatDump(alloc, blocks) catch |e| {
                return reportError(err, "dump", path, e);
            };
            defer alloc.free(formatted);
            try out.writeAll(formatted);
        },
        .init => |path| {
            initDb(io, path) catch |e| {
                const diag: Diagnostic = switch (e) {
                    error.DbNotEmpty => .{ .kind = .db_not_empty, .command = "init", .subject = path },
                    error.DbNotDirectory => .{ .kind = .path_not_directory, .command = "init", .subject = path },
                    else => .{
                        .kind = .init_failed,
                        .command = "init",
                        .subject = path,
                        .detail = stableErrorMessage(e),
                    },
                };
                try diag.write(err);
                return error.Reported;
            };
        },
        .update => |c| try executeWrite(alloc, io, c, ctx, .update, err),
        .register => |c| try executeWrite(alloc, io, c, ctx, .register, err),
        .recache => |selector| {
            const path = resolveSelectorPath(alloc, selector, ctx) catch |e| {
                return reportError(err, "recache", "", e);
            };
            defer alloc.free(path);

            // Validation only: binary package-cache generation is tracked in:
            // https://github.com/adinapoli/rusholme/issues/1047
            var failure: LoadFailure = .{};
            defer failure.deinit(alloc);
            const blocks = loadDbInner(alloc, io, path, isUserSelector(selector), &failure) catch |e| {
                if (e == error.OutOfMemory) return e;
                if (failure.kind) |kind| {
                    const subject = failure.path orelse path;
                    const diag: Diagnostic = if (kind == .io_error)
                        errorDiagnostic("recache", subject, e)
                    else
                        .{ .kind = kind, .command = "recache", .subject = subject };
                    try diag.write(err);
                    return error.Reported;
                }
                return reportError(err, "recache", path, e);
            };
            defer freeBlocks(alloc, blocks);
        },
    }
}

/// Execute a GHC-compatible package protocol command.
///
/// `args` starts with the subcommand (`dump`, `init`, `update`, `register`,
/// `recache`).  Diagnostics are written to `err`; command data (only `dump`)
/// is written to `out`.  Returns the process exit code (0 success, 1 user
/// error); allocation errors propagate.
pub fn run(
    alloc: std.mem.Allocator,
    io: Io,
    args: []const []const u8,
    ctx: Context,
    out: *Io.Writer,
    err: *Io.Writer,
) !u8 {
    const cmd = (try parseArgs(alloc, args, err)) orelse {
        try err.flush();
        return 1;
    };

    executeCommand(alloc, io, cmd, ctx, out, err) catch |e| {
        if (e == error.Reported) {
            try err.flush();
            try out.flush();
            return 1;
        }
        if (e == error.OutOfMemory) return e;
        const diag = errorDiagnostic(commandName(cmd), "", e);
        try diag.write(err);
        try err.flush();
        try out.flush();
        return 1;
    };

    try out.flush();
    try err.flush();
    return 0;
}

// ── Tests ─────────────────────────────────────────────────────────────────────

fn tmpDirPath(alloc: std.mem.Allocator, tmp: *std.testing.TmpDir) ![]const u8 {
    const path_z = try std.Io.Dir.realPathFileAlloc(tmp.dir, std.testing.io, ".", alloc);
    defer alloc.free(path_z);
    return alloc.dupe(u8, path_z);
}

fn writeTestFile(path: []const u8, content: []const u8) !void {
    const dir_path = std.fs.path.dirname(path) orelse ".";
    try std.Io.Dir.cwd().createDirPath(std.testing.io, dir_path);
    const file = try std.Io.Dir.createFile(.cwd(), std.testing.io, path, .{});
    defer file.close(std.testing.io);
    try file.writeStreamingAll(std.testing.io, content);
}

fn joinPath(alloc: std.mem.Allocator, a: []const u8, b: []const u8) ![]const u8 {
    return std.fs.path.join(alloc, &.{ a, b });
}

test "formatIpi and parseIpi round-trip all supported fields" {
    const alloc = std.testing.allocator;
    const ipi = Ipi{
        .name = "base",
        .version = "4.18.2.1",
        .id = "base-4.18.2.1",
        .key = "base-key",
        .abi = "abcdef0123456789",
        .exposed = true,
        .exposed_modules = &.{ "Prelude", "Data.List" },
        .depends = &.{ "ghc-prim-0.11.0", "ghc-internal-9.10.1" },
        .import_dirs = &.{"/opt/base/imports"},
        .library_dirs = &.{"/opt/base/lib"},
    };

    const text = try formatIpi(alloc, ipi);
    defer alloc.free(text);

    try std.testing.expectEqualStrings(
        \\name: base
        \\version: 4.18.2.1
        \\id: base-4.18.2.1
        \\key: base-key
        \\abi: abcdef0123456789
        \\exposed: True
        \\exposed-modules: Prelude Data.List
        \\depends: ghc-prim-0.11.0 ghc-internal-9.10.1
        \\import-dirs: /opt/base/imports
        \\library-dirs: /opt/base/lib
        \\
    , text);

    var parsed = try parseIpi(alloc, text);
    defer parsed.deinit(alloc);

    try std.testing.expectEqualStrings("base", parsed.name);
    try std.testing.expectEqualStrings("4.18.2.1", parsed.version);
    try std.testing.expectEqualStrings("base-4.18.2.1", parsed.id);
    try std.testing.expectEqualStrings("base-key", parsed.key.?);
    try std.testing.expectEqualStrings("abcdef0123456789", parsed.abi.?);
    try std.testing.expect(parsed.exposed);
    try std.testing.expectEqual(@as(usize, 2), parsed.exposed_modules.len);
    try std.testing.expectEqualStrings("Prelude", parsed.exposed_modules[0]);
    try std.testing.expectEqualStrings("Data.List", parsed.exposed_modules[1]);
    try std.testing.expectEqual(@as(usize, 2), parsed.depends.len);
    try std.testing.expectEqualStrings("ghc-internal-9.10.1", parsed.depends[1]);
    try std.testing.expectEqualStrings("/opt/base/imports", parsed.import_dirs[0]);
    try std.testing.expectEqualStrings("/opt/base/lib", parsed.library_dirs[0]);
}

test "parseIpi handles continuation lines, unknown fields, and id fallback" {
    const alloc = std.testing.allocator;
    const source =
        \\name: demo
        \\version: 1.2.3
        \\exposed-modules:
        \\    Demo.One
        \\    Demo.Two
        \\maintainer: Someone
        \\    Else
        \\depends: base-4.18
        \\    containers-0.7
        \\exposed: False
        \\
    ;

    var ipi = try parseIpi(alloc, source);
    defer ipi.deinit(alloc);

    try std.testing.expectEqualStrings("demo-1.2.3", ipi.id);
    try std.testing.expect(!ipi.exposed);
    try std.testing.expectEqual(@as(usize, 2), ipi.exposed_modules.len);
    try std.testing.expectEqualStrings("Demo.Two", ipi.exposed_modules[1]);
    try std.testing.expectEqual(@as(usize, 2), ipi.depends.len);
    try std.testing.expectEqualStrings("containers-0.7", ipi.depends[1]);
}

test "parseIpi rejects malformed input" {
    const alloc = std.testing.allocator;

    try std.testing.expectError(error.IpiMissingName, parseIpi(alloc, "version: 1.0\n"));
    try std.testing.expectError(error.IpiMissingVersion, parseIpi(alloc, "name: demo\n"));
    try std.testing.expectError(error.IpiMalformedLine, parseIpi(alloc, "name: demo\nversion: 1.0\ngarbage\n"));
    try std.testing.expectError(error.IpiInvalidId, parseIpi(alloc, "name: demo\nversion: 1.0\nid: ../escape\n"));
    try std.testing.expectError(error.IpiInvalidId, parseIpi(alloc, "name: demo\nversion: 1.0\nid: ..\n"));
    try std.testing.expectError(error.IpiInvalidAbi, parseIpi(alloc, "name: demo\nversion: 1.0\nabi: not-valid!\n"));
    try std.testing.expectError(
        error.IpiInvalidExposed,
        parseIpi(alloc, "name: demo\nversion: 1.0\nexposed: maybe\n"),
    );
}

test "formatDump and splitDump handle empty and multi-block output" {
    const alloc = std.testing.allocator;

    const empty = try formatDump(alloc, &.{});
    defer alloc.free(empty);
    try std.testing.expectEqualStrings("", empty);
    const empty_blocks = try splitDump(alloc, empty);
    defer alloc.free(empty_blocks);
    try std.testing.expectEqual(@as(usize, 0), empty_blocks.len);

    const ws_blocks = try splitDump(alloc, "  \n\t\r\n");
    defer alloc.free(ws_blocks);
    try std.testing.expectEqual(@as(usize, 0), ws_blocks.len);

    const blocks = [_][]const u8{ "name: a\nversion: 1", "name: b\nversion: 2\n" };
    const text = try formatDump(alloc, &blocks);
    defer alloc.free(text);
    try std.testing.expectEqualStrings("name: a\nversion: 1\n---\nname: b\nversion: 2\n", text);

    const split = try splitDump(alloc, text);
    defer alloc.free(split);
    try std.testing.expectEqual(@as(usize, 2), split.len);
    try std.testing.expectEqualStrings(blocks[0], split[0]);
    try std.testing.expectEqualStrings("name: b\nversion: 2", split[1]);

    const crlf = try splitDump(alloc, "a\r\n---\r\nb\r\n");
    defer alloc.free(crlf);
    try std.testing.expectEqual(@as(usize, 2), crlf.len);
    try std.testing.expectEqualStrings("a", crlf[0]);
    try std.testing.expectEqualStrings("b", crlf[1]);

    try std.testing.expectError(
        error.InvalidSeparator,
        formatDump(alloc, &.{"name: a\nversion: 1\n---\nboom"}),
    );
}

test "initDb creates empty idempotent db and rejects non-empty or file" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db_path = try joinPath(alloc, tmp_abs, "db");
    defer alloc.free(db_path);

    try initDb(std.testing.io, db_path);
    try initDb(std.testing.io, db_path);

    const file_path = try joinPath(alloc, db_path, "entry.conf");
    defer alloc.free(file_path);
    try writeTestFile(file_path, "name: a\nversion: 1\n");

    try std.testing.expectError(error.DbNotEmpty, initDb(std.testing.io, db_path));
    try std.testing.expectError(error.DbNotDirectory, initDb(std.testing.io, file_path));
}

test "loadDb maps JSON store entries to legacy IPI" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    var s = try store.init(alloc, std.testing.io, tmp_abs);
    defer s.deinit();

    const desc_text =
        \\name = "mapped-pkg"
        \\version = "0.5.0"
        \\exposed-modules = ["Mapped.Module"]
        \\depends = ["base-4.18"]
        \\
    ;
    const desc = try descriptor.parse(alloc, desc_text);
    defer desc.deinit(alloc);
    const key = try store.computeKey(alloc, desc.name, desc.version, desc_text);
    defer alloc.free(key);
    try s.register(std.testing.io, key, desc_text, desc);

    const blocks = try loadDb(alloc, std.testing.io, tmp_abs, false);
    defer freeBlocks(alloc, blocks);
    try std.testing.expectEqual(@as(usize, 1), blocks.len);

    var ipi = try parseIpi(alloc, blocks[0]);
    defer ipi.deinit(alloc);
    try std.testing.expectEqualStrings("mapped-pkg", ipi.name);
    try std.testing.expectEqualStrings("0.5.0", ipi.version);
    try std.testing.expectEqualStrings("mapped-pkg-0.5.0", ipi.id);
    try std.testing.expectEqualStrings("mapped-pkg-0.5.0", ipi.key.?);
    try std.testing.expect(ipi.exposed);
    try std.testing.expect(ipi.abi != null);
    try std.testing.expectEqual(@as(usize, 1), ipi.exposed_modules.len);
    try std.testing.expectEqualStrings("Mapped.Module", ipi.exposed_modules[0]);
    try std.testing.expectEqual(@as(usize, 1), ipi.depends.len);
    try std.testing.expectEqualStrings("base-4.18", ipi.depends[0]);
    try std.testing.expectEqual(@as(usize, 1), ipi.import_dirs.len);
    try std.testing.expect(std.mem.endsWith(u8, ipi.import_dirs[0], "mapped-pkg-0.5.0"));
}

test "loadDb reads GHC text confs raw and sorted, plus nested package.conf.d" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db_path = try joinPath(alloc, tmp_abs, "db");
    defer alloc.free(db_path);
    const nested = try joinPath(alloc, db_path, "package.conf.d");
    defer alloc.free(nested);
    try std.Io.Dir.cwd().createDirPath(std.testing.io, nested);

    const b_path = try joinPath(alloc, nested, "b.conf");
    defer alloc.free(b_path);
    try writeTestFile(b_path, "name: b\nversion: 2\nid: b-2\ncustom-field: keep me\n");
    const a_path = try joinPath(alloc, nested, "a.conf");
    defer alloc.free(a_path);
    try writeTestFile(a_path, "name: a\nversion: 1\nid: a-1\n");

    const blocks = try loadDb(alloc, std.testing.io, db_path, false);
    defer freeBlocks(alloc, blocks);
    try std.testing.expectEqual(@as(usize, 2), blocks.len);
    try std.testing.expectEqualStrings("name: a\nversion: 1\nid: a-1", blocks[0]);
    try std.testing.expectEqualStrings("name: b\nversion: 2\nid: b-2\ncustom-field: keep me", blocks[1]);
}

test "loadDb maps package-layout descriptors and handles missing user db" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db_path = try joinPath(alloc, tmp_abs, "store");
    defer alloc.free(db_path);
    const empty_conf_dir = try joinPath(alloc, db_path, "package.conf.d");
    defer alloc.free(empty_conf_dir);
    try std.Io.Dir.cwd().createDirPath(std.testing.io, empty_conf_dir);

    const pkg_dir = try joinPath(alloc, db_path, "stack-1.0.0");
    defer alloc.free(pkg_dir);
    const desc_path = try joinPath(alloc, pkg_dir, "stack-1.0.0.rhc-pkg");
    defer alloc.free(desc_path);
    try writeTestFile(desc_path,
        \\name = "stack"
        \\version = "1.0.0"
        \\exposed-modules = ["Stack.Top"]
        \\depends = ["base-4.18"]
        \\
    );

    const blocks = try loadDb(alloc, std.testing.io, db_path, false);
    defer freeBlocks(alloc, blocks);
    try std.testing.expectEqual(@as(usize, 1), blocks.len);

    var ipi = try parseIpi(alloc, blocks[0]);
    defer ipi.deinit(alloc);
    try std.testing.expectEqualStrings("stack-1.0.0", ipi.id);
    try std.testing.expectEqualStrings("stack-1.0.0", ipi.key.?);
    try std.testing.expect(ipi.exposed);
    try std.testing.expectEqualStrings("Stack.Top", ipi.exposed_modules[0]);

    const missing_path = try joinPath(alloc, tmp_abs, "missing-user-db");
    defer alloc.free(missing_path);
    const empty_blocks = try loadDb(alloc, std.testing.io, missing_path, true);
    defer freeBlocks(alloc, empty_blocks);
    try std.testing.expectEqual(@as(usize, 0), empty_blocks.len);
    try std.testing.expectError(error.DbNotFound, loadDb(alloc, std.testing.io, missing_path, false));
}

test "writeIpi: register duplicate, update overwrite, raw preservation" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db_path = try joinPath(alloc, tmp_abs, "db");
    defer alloc.free(db_path);
    try initDb(std.testing.io, db_path);

    const first =
        \\name: demo
        \\version: 1.0
        \\id: demo-1.0
        \\exposed: True
        \\exposed-modules: Demo.A Demo.B
        \\custom-field: preserved
    ;
    try writeIpi(alloc, std.testing.io, db_path, first, .register);
    try std.testing.expectError(
        error.DuplicatePackage,
        writeIpi(alloc, std.testing.io, db_path, first, .register),
    );

    const second = "name: demo\nversion: 2.0\nid: demo-1.0\nexposed: False\n";
    try writeIpi(alloc, std.testing.io, db_path, second, .update);

    const conf_path = try joinPath(alloc, db_path, "demo-1.0.conf");
    defer alloc.free(conf_path);
    const content = try std.Io.Dir.readFileAlloc(.cwd(), std.testing.io, conf_path, alloc, .limited(1024));
    defer alloc.free(content);
    try std.testing.expectEqualStrings(second, content);

    try std.testing.expectError(
        error.InvalidSeparator,
        writeIpi(alloc, std.testing.io, db_path, "name: x\nversion: 1\nid: x-1\n---\nname: y\n", .register),
    );
    try std.testing.expectError(
        error.IpiInvalidId,
        writeIpi(alloc, std.testing.io, db_path, "name: x\nversion: 1\nid: ../escape\n", .register),
    );
}

test "run handles Cabal argv shapes and selector ordering" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const global_path = try joinPath(alloc, tmp_abs, "global");
    defer alloc.free(global_path);
    try initDb(std.testing.io, global_path);

    const db1 = try joinPath(alloc, tmp_abs, "db1");
    defer alloc.free(db1);
    const db2 = try joinPath(alloc, tmp_abs, "db2");
    defer alloc.free(db2);
    const missing_user = try joinPath(alloc, tmp_abs, "user-missing");
    defer alloc.free(missing_user);

    const ctx = Context{
        .global_db = global_path,
        .user_db = missing_user,
        .stdin = .inherit,
    };

    // dump --global on empty db succeeds with no output.
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        const code = try run(alloc, std.testing.io, &.{ "dump", "--global", "-v0" }, ctx, &out.writer, &err_out.writer);
        try std.testing.expectEqual(@as(u8, 0), code);
        const stdout = try out.toOwnedSlice();
        defer alloc.free(stdout);
        try std.testing.expectEqual(@as(usize, 0), stdout.len);
    }

    // dump --user on missing db is empty and succeeds.
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        const code = try run(alloc, std.testing.io, &.{ "dump", "--user" }, ctx, &out.writer, &err_out.writer);
        try std.testing.expectEqual(@as(u8, 0), code);
    }

    // init positional and --package-db alias.
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        try std.testing.expectEqual(@as(u8, 0), try run(alloc, std.testing.io, &.{ "init", db1 }, ctx, &out.writer, &err_out.writer));
        const db2_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db2});
        defer alloc.free(db2_flag);
        try std.testing.expectEqual(@as(u8, 0), try run(alloc, std.testing.io, &.{ "init", db2_flag, "-v0" }, ctx, &out.writer, &err_out.writer));
    }

    // update with last selector winning (both attached and separated forms).
    {
        const ipi_text = "name: one\nversion: 1.0\nid: one-1.0\nexposed: True\nexposed-modules: One.Mod\n";
        const update_ctx = Context{
            .global_db = global_path,
            .user_db = missing_user,
            .stdin = .{ .data = ipi_text },
        };
        const db1_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db1});
        defer alloc.free(db1_flag);
        const db2_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db2});
        defer alloc.free(db2_flag);

        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        const code = try run(alloc, std.testing.io, &.{
            "update",                  "-",             "--global", "--no-user-package-db", db1_flag, db2_flag,
            "--enable-multi-instance", "--force-files", "-v0",
        }, update_ctx, &out.writer, &err_out.writer);
        try std.testing.expectEqual(@as(u8, 0), code);

        // db2 received it, db1 stayed empty.
        const db2_blocks = try loadDb(alloc, std.testing.io, db2, false);
        defer freeBlocks(alloc, db2_blocks);
        try std.testing.expectEqual(@as(usize, 1), db2_blocks.len);
        const db1_blocks = try loadDb(alloc, std.testing.io, db1, false);
        defer freeBlocks(alloc, db1_blocks);
        try std.testing.expectEqual(@as(usize, 0), db1_blocks.len);
        const global_blocks = try loadDb(alloc, std.testing.io, global_path, false);
        defer freeBlocks(alloc, global_blocks);
        try std.testing.expectEqual(@as(usize, 0), global_blocks.len);
    }

    // dump with --package-db=<path> -v0 emits the IPI.
    {
        const db2_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db2});
        defer alloc.free(db2_flag);
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        const code = try run(alloc, std.testing.io, &.{ "dump", db2_flag, "-v0" }, ctx, &out.writer, &err_out.writer);
        try std.testing.expectEqual(@as(u8, 0), code);
        const stdout = try out.toOwnedSlice();
        defer alloc.free(stdout);
        try std.testing.expect(std.mem.indexOf(u8, stdout, "name: one\n") != null);
        try std.testing.expect(std.mem.indexOf(u8, stdout, "id: one-1.0\n") != null);
        try std.testing.expect(std.mem.indexOf(u8, stdout, "exposed: True\n") != null);
    }

    // register via stdin data, duplicate diagnostic on stderr with clean stdout.
    {
        const ipi_text = "name: two\nversion: 2.0\nid: two-2.0\nexposed: True\n";
        const reg_ctx = Context{
            .global_db = global_path,
            .user_db = missing_user,
            .stdin = .{ .data = ipi_text },
        };
        const db2_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db2});
        defer alloc.free(db2_flag);
        {
            var out: std.Io.Writer.Allocating = .init(alloc);
            defer out.deinit();
            var err_out: std.Io.Writer.Allocating = .init(alloc);
            defer err_out.deinit();
            const code = try run(alloc, std.testing.io, &.{ "register", "-", db2_flag }, reg_ctx, &out.writer, &err_out.writer);
            try std.testing.expectEqual(@as(u8, 0), code);
        }
        {
            var out: std.Io.Writer.Allocating = .init(alloc);
            defer out.deinit();
            var err_out: std.Io.Writer.Allocating = .init(alloc);
            defer err_out.deinit();
            const code = try run(alloc, std.testing.io, &.{ "register", "-", db2_flag }, reg_ctx, &out.writer, &err_out.writer);
            try std.testing.expectEqual(@as(u8, 1), code);
            const stdout = try out.toOwnedSlice();
            defer alloc.free(stdout);
            try std.testing.expectEqual(@as(usize, 0), stdout.len);
            const stderr = try err_out.toOwnedSlice();
            defer alloc.free(stderr);
            try std.testing.expect(std.mem.indexOf(u8, stderr, "already registered") != null);
        }
    }

    // recache with separated --package-db form succeeds, malformed conf fails.
    {
        const db2_args = [_][]const u8{ "recache", "--package-db", db2, "-v0" };
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        try std.testing.expectEqual(@as(u8, 0), try run(alloc, std.testing.io, &db2_args, ctx, &out.writer, &err_out.writer));

        const bad_path = try joinPath(alloc, db2, "bad.conf");
        defer alloc.free(bad_path);
        try writeTestFile(bad_path, "not a field\n");
        var out2: std.Io.Writer.Allocating = .init(alloc);
        defer out2.deinit();
        var err2: std.Io.Writer.Allocating = .init(alloc);
        defer err2.deinit();
        try std.testing.expectEqual(@as(u8, 1), try run(alloc, std.testing.io, &db2_args, ctx, &out2.writer, &err2.writer));
    }

    // Missing selector, unknown option, and missing DB diagnostics.
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        try std.testing.expectEqual(@as(u8, 1), try run(alloc, std.testing.io, &.{ "dump", "-v0" }, ctx, &out.writer, &err_out.writer));
        const stderr = try err_out.toOwnedSlice();
        defer alloc.free(stderr);
        try std.testing.expect(std.mem.indexOf(u8, stderr, "missing package database selector") != null);
    }
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        try std.testing.expectEqual(@as(u8, 1), try run(alloc, std.testing.io, &.{ "dump", "--bogus" }, ctx, &out.writer, &err_out.writer));
        const stderr = try err_out.toOwnedSlice();
        defer alloc.free(stderr);
        try std.testing.expect(std.mem.indexOf(u8, stderr, "unknown option") != null);
    }
    {
        const missing_db = try joinPath(alloc, tmp_abs, "nope");
        defer alloc.free(missing_db);
        const missing_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{missing_db});
        defer alloc.free(missing_flag);
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        try std.testing.expectEqual(@as(u8, 1), try run(alloc, std.testing.io, &.{ "dump", missing_flag }, ctx, &out.writer, &err_out.writer));
        const stderr = try err_out.toOwnedSlice();
        defer alloc.free(stderr);
        try std.testing.expect(std.mem.indexOf(u8, stderr, "not found") != null);
    }
}

test "writeIpi targets nested package.conf.d and loadDb sees the new entry" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db_path = try joinPath(alloc, tmp_abs, "store");
    defer alloc.free(db_path);
    const nested = try joinPath(alloc, db_path, "package.conf.d");
    defer alloc.free(nested);
    try std.Io.Dir.cwd().createDirPath(std.testing.io, nested);

    const ipi_text = "name: nested\nversion: 1.0\nid: nested-1.0\nexposed: True\n";
    try writeIpi(alloc, std.testing.io, db_path, ipi_text, .update);

    const nested_conf = try joinPath(alloc, nested, "nested-1.0.conf");
    defer alloc.free(nested_conf);
    const content = try std.Io.Dir.readFileAlloc(.cwd(), std.testing.io, nested_conf, alloc, .limited(1024));
    defer alloc.free(content);
    try std.testing.expectEqualStrings(ipi_text, content);

    const blocks = try loadDb(alloc, std.testing.io, db_path, false);
    defer freeBlocks(alloc, blocks);
    try std.testing.expectEqual(@as(usize, 1), blocks.len);
    var parsed = try parseIpi(alloc, blocks[0]);
    defer parsed.deinit(alloc);
    try std.testing.expectEqualStrings("nested-1.0", parsed.id);
}

test "package-layout root update merges .conf entries with descriptors" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db_path = try joinPath(alloc, tmp_abs, "store");
    defer alloc.free(db_path);
    const pkg_dir = try joinPath(alloc, db_path, "stack-1.0.0");
    defer alloc.free(pkg_dir);
    const desc_path = try joinPath(alloc, pkg_dir, "stack-1.0.0.rhc-pkg");
    defer alloc.free(desc_path);
    try writeTestFile(desc_path,
        \\name = "stack"
        \\version = "1.0.0"
        \\exposed-modules = ["Stack.Top"]
        \\depends = ["base-4.18"]
        \\
    );

    const ipi_text = "name: newer\nversion: 2.0\nid: newer-2.0\nexposed: True\n";
    try writeIpi(alloc, std.testing.io, db_path, ipi_text, .update);

    const blocks = try loadDb(alloc, std.testing.io, db_path, false);
    defer freeBlocks(alloc, blocks);
    try std.testing.expectEqual(@as(usize, 2), blocks.len);

    var saw_stack = false;
    var saw_newer = false;
    for (blocks) |block| {
        var parsed = try parseIpi(alloc, block);
        defer parsed.deinit(alloc);
        if (std.mem.eql(u8, parsed.id, "stack-1.0.0")) saw_stack = true;
        if (std.mem.eql(u8, parsed.id, "newer-2.0")) saw_newer = true;
    }
    try std.testing.expect(saw_stack);
    try std.testing.expect(saw_newer);
}

test "formatIpi quotes list tokens and parseIpi unescapes them" {
    const alloc = std.testing.allocator;
    const ipi = Ipi{
        .name = "demo",
        .version = "1.0",
        .id = "demo-1.0",
        .exposed = true,
        .exposed_modules = &.{"Demo.One"},
        .depends = &.{"base-4.18"},
        .import_dirs = &.{"/opt/my libs/demo-1.0"},
        .library_dirs = &.{ "line\nbreak\t\"q\"\\z", "comma,token" },
    };
    const text = try formatIpi(alloc, ipi);
    defer alloc.free(text);

    try std.testing.expect(std.mem.indexOf(u8, text, "import-dirs: \"/opt/my libs/demo-1.0\"\n") != null);
    try std.testing.expect(std.mem.indexOf(
        u8,
        text,
        "library-dirs: \"line\\nbreak\\t\\\"q\\\"\\\\z\" \"comma,token\"\n",
    ) != null);

    var parsed = try parseIpi(alloc, text);
    defer parsed.deinit(alloc);
    try std.testing.expectEqualStrings("/opt/my libs/demo-1.0", parsed.import_dirs[0]);
    try std.testing.expectEqualStrings("line\nbreak\t\"q\"\\z", parsed.library_dirs[0]);
    try std.testing.expectEqualStrings("comma,token", parsed.library_dirs[1]);

    const escaped = "name: esc\nversion: 1\nid: esc-1\nlibrary-dirs: \"a\\tb\\r\\x41\\\\c\\\"\"\n";
    var parsed_esc = try parseIpi(alloc, escaped);
    defer parsed_esc.deinit(alloc);
    try std.testing.expectEqualStrings("a\tb\rA\\c\"", parsed_esc.library_dirs[0]);

    try std.testing.expectError(
        error.IpiMalformedLine,
        parseIpi(alloc, "name: e\nversion: 1\nlibrary-dirs: \"unterminated\n"),
    );
    try std.testing.expectError(
        error.IpiMalformedLine,
        parseIpi(alloc, "name: e\nversion: 1\nlibrary-dirs: \"bad\\q\"\n"),
    );
}

test "formatIpi disambiguates hex escapes for Cabal and round-trips quotes" {
    const alloc = std.testing.allocator;
    const ipi = Ipi{
        .name = "esc",
        .version = "1.0",
        .id = "esc-1.0",
        .import_dirs = &.{ "/tmp/ctrl\x01ctrl", "/tmp/hex\x1ff", "/tmp/end\x7f" },
        .library_dirs = &.{ "/tmp/q\"uote", "/tmp/back\\slash", "/tmp/comma,token" },
    };
    const text = try formatIpi(alloc, ipi);
    defer alloc.free(text);

    // \\x01 before hex digit 'c' is followed by \\& so Cabal reads 0x01, not
    // 0x1c; non-hex and trailing escapes need no protection.
    try std.testing.expect(std.mem.indexOf(
        u8,
        text,
        "import-dirs: \"/tmp/ctrl\\x01\\&ctrl\" \"/tmp/hex\\x1f\\&f\" \"/tmp/end\\x7f\"\n",
    ) != null);
    try std.testing.expect(std.mem.indexOf(u8, text, "\\x01c") == null);

    var parsed = try parseIpi(alloc, text);
    defer parsed.deinit(alloc);
    try std.testing.expectEqualStrings("/tmp/ctrl\x01ctrl", parsed.import_dirs[0]);
    try std.testing.expectEqualStrings("/tmp/hex\x1ff", parsed.import_dirs[1]);
    try std.testing.expectEqualStrings("/tmp/end\x7f", parsed.import_dirs[2]);
    try std.testing.expectEqualStrings("/tmp/q\"uote", parsed.library_dirs[0]);
    try std.testing.expectEqualStrings("/tmp/back\\slash", parsed.library_dirs[1]);
    try std.testing.expectEqualStrings("/tmp/comma,token", parsed.library_dirs[2]);

    // Raw quote in an unquoted token (as emitted by ghc-pkg/Cabal dump).
    var raw_quote = try parseIpi(alloc, "name: q\nversion: 1.0\nid: q-1.0\nimport-dirs: /tmp/q\"uote\n");
    defer raw_quote.deinit(alloc);
    try std.testing.expectEqualStrings("/tmp/q\"uote", raw_quote.import_dirs[0]);
}

test "parseIpi decodes Haskell/Cabal escapes like Cabal showToken" {
    const alloc = std.testing.allocator;
    const source =
        "name: esc\nversion: 1.0\nid: esc-1.0\n" ++
        "import-dirs: /tmp/q\"uote\n" ++
        "library-dirs: \"/tmp/ctrl\\x01\\&ctrl\" \"/tmp/xy\\x41A\" \"/tmp/hex\\x41\" " ++
        "\"/tmp/simple\\a\\b\\f\\v\\\\\\\"\\'\" " ++
        "\"/tmp/ctrl\\^A\\SOH\\SO\\NUL\\DEL\" \"/tmp/num\\233\\o101\\123\"\n";
    var ipi = try parseIpi(alloc, source);
    defer ipi.deinit(alloc);

    try std.testing.expectEqualStrings("/tmp/q\"uote", ipi.import_dirs[0]);
    try std.testing.expectEqualStrings("/tmp/ctrl\x01ctrl", ipi.library_dirs[0]);
    // \\x41A consumes all hex digits (U+041A), encoded as UTF-8.
    try std.testing.expectEqualStrings("/tmp/xy\xd0\x9a", ipi.library_dirs[1]);
    try std.testing.expectEqualStrings("/tmp/hexA", ipi.library_dirs[2]);
    try std.testing.expectEqualStrings("/tmp/simple\x07\x08\x0c\x0b\\\"'", ipi.library_dirs[3]);
    try std.testing.expectEqualStrings("/tmp/ctrl\x01\x01\x0e\x00\x7f", ipi.library_dirs[4]);
    // \\233 is U+00E9 (UTF-8), \\o101 is 'A', \\123 is decimal 123 ('{').
    try std.testing.expectEqualStrings("/tmp/num\xc3\xa9A{", ipi.library_dirs[5]);

    try std.testing.expectError(
        error.IpiMalformedLine,
        parseIpi(alloc, "name: e\nversion: 1\nid: e-1\nimport-dirs: \"\\x\"\n"),
    );
    try std.testing.expectError(
        error.IpiMalformedLine,
        parseIpi(alloc, "name: e\nversion: 1\nid: e-1\nimport-dirs: \"\\x110000\"\n"),
    );
    try std.testing.expectError(
        error.IpiMalformedLine,
        parseIpi(alloc, "name: e\nversion: 1\nid: e-1\nimport-dirs: \"\\o8\"\n"),
    );
}

test "parseIpi matches longest named ASCII escape prefix" {
    const alloc = std.testing.allocator;
    const source =
        "name: e\nversion: 1.0\nid: e-1.0\n" ++
        "import-dirs: \"/tmp/names\\SOX\\SOHX\\DELX\\SPA\\SO\\&H\"\n";
    var ipi = try parseIpi(alloc, source);
    defer ipi.deinit(alloc);
    try std.testing.expectEqualStrings("/tmp/names\x0eX\x01X\x7fX A\x0eH", ipi.import_dirs[0]);

    try std.testing.expectError(
        error.IpiMalformedLine,
        parseIpi(alloc, "name: e\nversion: 1\nid: e-1\nimport-dirs: \"\\XYZ\"\n"),
    );
}

test "loadDb/writeIpi round-trip raw quotes and Cabal escapes verbatim" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db1 = try joinPath(alloc, tmp_abs, "db1");
    defer alloc.free(db1);
    const db2 = try joinPath(alloc, tmp_abs, "db2");
    defer alloc.free(db2);
    try initDb(std.testing.io, db1);
    try initDb(std.testing.io, db2);

    const raw =
        "name: q\nversion: 1.0\nid: q-1.0\nexposed: True\n" ++
        "import-dirs: /tmp/q\"uote \"/tmp/ctrl\\x01\\&ctrl\"\n";
    const conf_path = try joinPath(alloc, db1, "q-1.0.conf");
    defer alloc.free(conf_path);
    try writeTestFile(conf_path, raw);

    const blocks = try loadDb(alloc, std.testing.io, db1, false);
    defer freeBlocks(alloc, blocks);
    try std.testing.expectEqual(@as(usize, 1), blocks.len);
    try std.testing.expectEqualStrings("name: q\nversion: 1.0\nid: q-1.0\nexposed: True\nimport-dirs: /tmp/q\"uote \"/tmp/ctrl\\x01\\&ctrl\"", blocks[0]);

    var parsed = try parseIpi(alloc, blocks[0]);
    defer parsed.deinit(alloc);
    try std.testing.expectEqualStrings("/tmp/q\"uote", parsed.import_dirs[0]);
    try std.testing.expectEqualStrings("/tmp/ctrl\x01ctrl", parsed.import_dirs[1]);

    const dumped = try formatDump(alloc, blocks);
    defer alloc.free(dumped);
    const split = try splitDump(alloc, dumped);
    defer alloc.free(split);
    try std.testing.expectEqual(@as(usize, 1), split.len);
    const with_nl = try std.fmt.allocPrint(alloc, "{s}\n", .{split[0]});
    defer alloc.free(with_nl);
    try writeIpi(alloc, std.testing.io, db2, with_nl, .update);

    const blocks2 = try loadDb(alloc, std.testing.io, db2, false);
    defer freeBlocks(alloc, blocks2);
    try std.testing.expectEqual(@as(usize, 1), blocks2.len);
    try std.testing.expectEqualStrings(blocks[0], blocks2[0]);
}

test "formatIpi rejects unsafe synthesized field values" {
    const alloc = std.testing.allocator;
    try std.testing.expectError(error.IpiInvalidName, formatIpi(alloc, .{
        .name = "bad\nname",
        .version = "1.0",
        .id = "bad-name-1.0",
    }));
    try std.testing.expectError(error.IpiInvalidVersion, formatIpi(alloc, .{
        .name = "demo",
        .version = "1.0\nid: evil",
        .id = "demo-1.0",
    }));
    try std.testing.expectError(error.IpiInvalidModule, formatIpi(alloc, .{
        .name = "demo",
        .version = "1.0",
        .id = "demo-1.0",
        .exposed_modules = &.{"Demo\nid: evil"},
    }));
    try std.testing.expectError(error.IpiInvalidDepends, formatIpi(alloc, .{
        .name = "demo",
        .version = "1.0",
        .id = "demo-1.0",
        .depends = &.{"base\nid: evil"},
    }));
    try std.testing.expectError(error.IpiInvalidKey, formatIpi(alloc, .{
        .name = "demo",
        .version = "1.0",
        .id = "demo-1.0",
        .key = "bad key",
    }));
    try std.testing.expectError(error.IpiInvalidAbi, formatIpi(alloc, .{
        .name = "demo",
        .version = "1.0",
        .id = "demo-1.0",
        .abi = "not-alnum",
    }));

    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);
    const db_path = try joinPath(alloc, tmp_abs, "store");
    defer alloc.free(db_path);
    const pkg_dir = try joinPath(alloc, db_path, "bad-1.0");
    defer alloc.free(pkg_dir);
    const desc_path = try joinPath(alloc, pkg_dir, "bad-1.0.rhc-pkg");
    defer alloc.free(desc_path);
    try writeTestFile(desc_path,
        \\name = "bad"
        \\version = "1.0"
        \\exposed-modules = ["Bad\nid: evil"]
        \\
    );
    try std.testing.expectError(error.IpiInvalidModule, loadDb(alloc, std.testing.io, db_path, false));
}

test "parseIpi appends repeated monoidal list fields" {
    const alloc = std.testing.allocator;
    const source =
        \\name: mono
        \\version: 1.0
        \\id: mono-1.0
        \\exposed-modules: Mono.A
        \\    Mono.B
        \\exposed-modules: Mono.C
        \\depends: base-4.18
        \\depends: ghc-prim-0.11
        \\
    ;
    var ipi = try parseIpi(alloc, source);
    defer ipi.deinit(alloc);
    try std.testing.expectEqual(@as(usize, 3), ipi.exposed_modules.len);
    try std.testing.expectEqualStrings("Mono.C", ipi.exposed_modules[2]);
    try std.testing.expectEqual(@as(usize, 2), ipi.depends.len);
    try std.testing.expectEqualStrings("ghc-prim-0.11", ipi.depends[1]);
}

test "run accepts global flags before the subcommand" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db_path = try joinPath(alloc, tmp_abs, "db");
    defer alloc.free(db_path);
    try initDb(std.testing.io, db_path);

    const db_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db_path});
    defer alloc.free(db_flag);

    const ipi_text = "name: pre\nversion: 1.0\nid: pre-1.0\nexposed: True\n";
    const ctx = Context{
        .global_db = db_path,
        .stdin = .{ .data = ipi_text },
    };

    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        const code = try run(
            alloc,
            std.testing.io,
            &.{ "--package-db", db_path, "update", "-", "-v0" },
            ctx,
            &out.writer,
            &err_out.writer,
        );
        try std.testing.expectEqual(@as(u8, 0), code);
        try std.testing.expectEqual(@as(usize, 0), err_out.writer.end);
    }
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        const code = try run(
            alloc,
            std.testing.io,
            &.{ "--no-user-package-db", "--global", "dump", "-v0" },
            ctx,
            &out.writer,
            &err_out.writer,
        );
        try std.testing.expectEqual(@as(u8, 0), code);
        try std.testing.expect(std.mem.indexOf(u8, out.writer.buffered(), "id: pre-1.0\n") != null);
        try std.testing.expectEqual(@as(usize, 0), err_out.writer.end);
    }
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        const code = try run(
            alloc,
            std.testing.io,
            &.{ db_flag, "recache", "-v0" },
            ctx,
            &out.writer,
            &err_out.writer,
        );
        try std.testing.expectEqual(@as(u8, 0), code);
        try std.testing.expectEqual(@as(usize, 0), err_out.writer.end);
    }
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        const code = try run(
            alloc,
            std.testing.io,
            &.{ "--global", "dump" },
            ctx,
            &out.writer,
            &err_out.writer,
        );
        try std.testing.expectEqual(@as(u8, 0), code);
        try std.testing.expect(std.mem.indexOf(u8, out.writer.buffered(), "id: pre-1.0\n") != null);
    }
}

test "structured diagnostics produce stable messages and clean stdout" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db_path = try joinPath(alloc, tmp_abs, "db");
    defer alloc.free(db_path);
    try initDb(std.testing.io, db_path);
    const db_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{db_path});
    defer alloc.free(db_flag);

    const ctx = Context{ .stdin = .{ .data = "name: d\nversion: 1.0\nid: d-1.0\n" } };

    // Missing database has an exact, stable message and clean stdout.
    {
        const missing = try joinPath(alloc, tmp_abs, "missing");
        defer alloc.free(missing);
        const missing_flag = try std.fmt.allocPrint(alloc, "--package-db={s}", .{missing});
        defer alloc.free(missing_flag);
        const expected = try std.fmt.allocPrint(alloc, "rhc pkg dump: package database not found: {s}\n", .{missing});
        defer alloc.free(expected);
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        try std.testing.expectEqual(@as(u8, 1), try run(alloc, std.testing.io, &.{ "dump", missing_flag }, ctx, &out.writer, &err_out.writer));
        try std.testing.expectEqual(@as(usize, 0), out.writer.end);
        try std.testing.expectEqualStrings(expected, err_out.writer.buffered());
    }

    // Unconfigured global database.
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        try std.testing.expectEqual(@as(u8, 1), try run(alloc, std.testing.io, &.{ "dump", "--global" }, ctx, &out.writer, &err_out.writer));
        try std.testing.expectEqual(@as(usize, 0), out.writer.end);
        try std.testing.expectEqualStrings("rhc pkg dump: global package database is not configured\n", err_out.writer.buffered());
    }

    // Duplicate register keeps stdout clean and names the database.
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        try std.testing.expectEqual(@as(u8, 0), try run(alloc, std.testing.io, &.{ "register", "-", db_flag }, ctx, &out.writer, &err_out.writer));
        out.clearRetainingCapacity();
        err_out.clearRetainingCapacity();
        const expected = try std.fmt.allocPrint(alloc, "rhc pkg register: package is already registered in {s}\n", .{db_path});
        defer alloc.free(expected);
        try std.testing.expectEqual(@as(u8, 1), try run(alloc, std.testing.io, &.{ "register", "-", db_flag }, ctx, &out.writer, &err_out.writer));
        try std.testing.expectEqual(@as(usize, 0), out.writer.end);
        try std.testing.expectEqualStrings(expected, err_out.writer.buffered());
    }

    // Missing selector and malformed entry are stable messages.
    {
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        try std.testing.expectEqual(@as(u8, 1), try run(alloc, std.testing.io, &.{ "dump", "-v0" }, ctx, &out.writer, &err_out.writer));
        try std.testing.expectEqualStrings(
            "rhc pkg dump: missing package database selector (expected --global, --user, or --package-db=<path>)\n",
            err_out.writer.buffered(),
        );
    }
    {
        const bad_path = try joinPath(alloc, db_path, "bad.conf");
        defer alloc.free(bad_path);
        try writeTestFile(bad_path, "not a field\n");
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        try std.testing.expectEqual(@as(u8, 1), try run(alloc, std.testing.io, &.{ "dump", db_flag }, ctx, &out.writer, &err_out.writer));
        try std.testing.expectEqual(@as(usize, 0), out.writer.end);
        const expected_bad = try std.fmt.allocPrint(
            alloc,
            "rhc pkg dump: invalid package database entry in {s}\n",
            .{bad_path},
        );
        defer alloc.free(expected_bad);
        try std.testing.expectEqualStrings(expected_bad, err_out.writer.buffered());
    }

    // Missing --user database is empty for reads only; writes report not found.
    {
        const missing_user = try joinPath(alloc, tmp_abs, "user-missing");
        defer alloc.free(missing_user);
        const user_ctx = Context{
            .user_db = missing_user,
            .stdin = .{ .data = "name: u\nversion: 1\nid: u-1\n" },
        };
        var out: std.Io.Writer.Allocating = .init(alloc);
        defer out.deinit();
        var err_out: std.Io.Writer.Allocating = .init(alloc);
        defer err_out.deinit();
        try std.testing.expectEqual(@as(u8, 0), try run(alloc, std.testing.io, &.{ "dump", "--user" }, user_ctx, &out.writer, &err_out.writer));
        out.clearRetainingCapacity();
        err_out.clearRetainingCapacity();
        const expected = try std.fmt.allocPrint(alloc, "rhc pkg update: package database not found: {s}\n", .{missing_user});
        defer alloc.free(expected);
        try std.testing.expectEqual(@as(u8, 1), try run(alloc, std.testing.io, &.{ "update", "-", "--user" }, user_ctx, &out.writer, &err_out.writer));
        try std.testing.expectEqual(@as(usize, 0), out.writer.end);
        try std.testing.expectEqualStrings(expected, err_out.writer.buffered());
    }
}

test "writeIpi atomic update preserves old entry on failure and cleans temp files" {
    const alloc = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const tmp_abs = try tmpDirPath(alloc, &tmp);
    defer alloc.free(tmp_abs);

    const db_path = try joinPath(alloc, tmp_abs, "db");
    defer alloc.free(db_path);
    try initDb(std.testing.io, db_path);

    const original = "name: keep\nversion: 1.0\nid: keep-1.0\nexposed: True\n";
    try writeIpi(alloc, std.testing.io, db_path, original, .register);
    try std.testing.expectError(
        error.IpiMissingName,
        writeIpi(alloc, std.testing.io, db_path, "version: 2.0\nid: keep-1.0\n", .update),
    );
    // Failure after the temp file is created: register link hits an existing
    // entry and must clean up the temp file without touching the original.
    try std.testing.expectError(
        error.DuplicatePackage,
        writeIpi(alloc, std.testing.io, db_path, "name: other\nversion: 2.0\nid: keep-1.0\nexposed: True\n", .register),
    );

    const conf_path = try joinPath(alloc, db_path, "keep-1.0.conf");
    defer alloc.free(conf_path);
    const content = try std.Io.Dir.readFileAlloc(.cwd(), std.testing.io, conf_path, alloc, .limited(1024));
    defer alloc.free(content);
    try std.testing.expectEqualStrings(original, content);

    var dir = try std.Io.Dir.cwd().openDir(std.testing.io, db_path, .{ .iterate = true });
    defer dir.close(std.testing.io);
    var count: usize = 0;
    var it = dir.iterate();
    while (try it.next(std.testing.io)) |entry| {
        count += 1;
        try std.testing.expectEqualStrings("keep-1.0.conf", entry.name);
    }
    try std.testing.expectEqual(@as(usize, 1), count);
}
