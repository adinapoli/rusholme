//! Cabal compiler-probe harness (#1030).
//!
//! Emulates the compiler-probe sequence that Cabal's GHC driver performs
//! against `zig-out/bin/rhc` and asserts that every response has the shape
//! Cabal expects. Pure parse-shape validators run unconditionally against
//! fixtures; the integration probes self-gate on the pre-#1029 CLI and skip
//! cleanly until the GHC-compatible query/driver layer lands.
//!
//! See docs/decisions/658-cabal-compatibility.md for the full contract.

const std = @import("std");
const testing = std.testing;
const process = std.process;
const options = @import("cabal_probe_options");

const rhc_path = options.rhc_path;

/// Exact diagnostic emitted by the clap-based top-level parser before #1029
/// added the GHC-compatible query flags.
const pre_1029_numeric_version_stderr = "Invalid argument '--numeric-version'\n";

const required_languages = [_][]const u8{
    "NoImplicitPrelude",
    "OverloadedStrings",
    "ScopedTypeVariables",
    "TypeApplications",
};

const required_info_keys = [_][]const u8{
    "Project name",
    "Project version",
    "Project Unit Id",
    "Target platform",
    "C compiler command",
    "C compiler flags",
    "C compiler link flags",
    "C++ compiler command",
    "C++ compiler flags",
    "ld command",
    "ld flags",
    "ar command",
    "strip command",
    "Have interpreter",
    "Support Backpack",
    "Uses unit IDs",
    "RTS ways",
};

const capability_info_keys = [_][]const u8{
    "Have interpreter",
    "Support Backpack",
    "Uses unit IDs",
};

// ── Pure validators ──────────────────────────────────────────────────────────

/// Validate a Cabal `Version`: one dot-separated run of decimal components,
/// optionally terminated by a newline (`--numeric-version` output).
fn isValidVersion(input: []const u8) bool {
    const body = std.mem.trimEnd(u8, input, "\r\n");
    if (body.len == 0) return false;

    var components = std.mem.splitScalar(u8, body, '.');
    var count: usize = 0;
    while (components.next()) |component| {
        if (component.len == 0) return false;
        for (component) |c| {
            if (!std.ascii.isDigit(c)) return false;
        }
        count += 1;
    }
    return count > 0;
}

/// Validate Cabal's `getExtensions` response shape: non-empty lines, the first
/// line is `Haskell2010`, every token is alphanumeric, and every extension
/// Rusholme actually accepts is advertised.
fn validateLanguages(input: []const u8) bool {
    if (input.len == 0) return false;
    const body = if (input[input.len - 1] == '\n') input[0 .. input.len - 1] else input;
    if (body.len == 0) return false;

    var seen = [_]bool{false} ** required_languages.len;
    var lines = std.mem.splitScalar(u8, body, '\n');
    var first = true;
    while (lines.next()) |line| {
        if (line.len == 0) return false;
        for (line) |c| {
            if (!std.ascii.isAlphanumeric(c)) return false;
        }
        if (first) {
            if (!std.mem.eql(u8, line, "Haskell2010")) return false;
            first = false;
        }
        for (required_languages, 0..) |required, index| {
            if (std.mem.eql(u8, line, required)) seen[index] = true;
        }
    }
    for (seen) |found| {
        if (!found) return false;
    }
    return true;
}

/// Validate `--print-libdir` / `--print-global-package-db` output: a single
/// non-empty line (Cabal strips surrounding whitespace).
fn validatePathOutput(input: []const u8) bool {
    const trimmed = std.mem.trim(u8, input, " \t\r\n");
    if (trimmed.len == 0) return false;
    for (trimmed) |c| {
        if (c == '\n' or c == '\r') return false;
    }
    return true;
}

/// Validate `--show-options` output: one `-`-prefixed token per line.
fn validateShowOptions(input: []const u8) bool {
    if (input.len == 0) return false;
    const body = if (input[input.len - 1] == '\n') input[0 .. input.len - 1] else input;
    if (body.len == 0) return false;

    var lines = std.mem.splitScalar(u8, body, '\n');
    while (lines.next()) |line| {
        if (line.len < 2 or line[0] != '-') return false;
        for (line) |c| {
            if (std.ascii.isWhitespace(c)) return false;
        }
    }
    return true;
}

// ── Haskell `[(String, String)]` parser for `--info` ────────────────────────

const InfoPair = struct {
    key: []u8,
    value: []u8,
};

const Info = struct {
    pairs: []InfoPair,

    fn deinit(self: *Info, allocator: std.mem.Allocator) void {
        for (self.pairs) |pair| {
            allocator.free(pair.key);
            allocator.free(pair.value);
        }
        allocator.free(self.pairs);
        self.* = undefined;
    }

    fn get(self: Info, key: []const u8) ?[]const u8 {
        for (self.pairs) |pair| {
            if (std.mem.eql(u8, pair.key, key)) return pair.value;
        }
        return null;
    }
};

const AsciiEscape = struct {
    name: []const u8,
    value: u8,
};

/// Haskell 2010 `ascii` escape names accepted by `Read`.
const ascii_escapes = [_]AsciiEscape{
    .{ .name = "NUL", .value = 0x00 },
    .{ .name = "SOH", .value = 0x01 },
    .{ .name = "STX", .value = 0x02 },
    .{ .name = "ETX", .value = 0x03 },
    .{ .name = "EOT", .value = 0x04 },
    .{ .name = "ENQ", .value = 0x05 },
    .{ .name = "ACK", .value = 0x06 },
    .{ .name = "BEL", .value = 0x07 },
    .{ .name = "BS", .value = 0x08 },
    .{ .name = "HT", .value = 0x09 },
    .{ .name = "LF", .value = 0x0a },
    .{ .name = "VT", .value = 0x0b },
    .{ .name = "FF", .value = 0x0c },
    .{ .name = "CR", .value = 0x0d },
    .{ .name = "SO", .value = 0x0e },
    .{ .name = "SI", .value = 0x0f },
    .{ .name = "DLE", .value = 0x10 },
    .{ .name = "DC1", .value = 0x11 },
    .{ .name = "DC2", .value = 0x12 },
    .{ .name = "DC3", .value = 0x13 },
    .{ .name = "DC4", .value = 0x14 },
    .{ .name = "NAK", .value = 0x15 },
    .{ .name = "SYN", .value = 0x16 },
    .{ .name = "ETB", .value = 0x17 },
    .{ .name = "CAN", .value = 0x18 },
    .{ .name = "EM", .value = 0x19 },
    .{ .name = "SUB", .value = 0x1a },
    .{ .name = "ESC", .value = 0x1b },
    .{ .name = "FS", .value = 0x1c },
    .{ .name = "GS", .value = 0x1d },
    .{ .name = "RS", .value = 0x1e },
    .{ .name = "US", .value = 0x1f },
    .{ .name = "SP", .value = 0x20 },
    .{ .name = "DEL", .value = 0x7f },
};

const InfoParser = struct {
    allocator: std.mem.Allocator,
    input: []const u8,
    pos: usize = 0,

    fn peek(self: *const InfoParser) ?u8 {
        if (self.pos >= self.input.len) return null;
        return self.input[self.pos];
    }

    fn consume(self: *InfoParser, expected: u8) bool {
        if (self.peek() == expected) {
            self.pos += 1;
            return true;
        }
        return false;
    }

    fn skipWhitespace(self: *InfoParser) !void {
        while (self.peek()) |c| {
            if (!std.ascii.isWhitespace(c)) break;
            self.pos += 1;
        }
    }

    fn parseString(self: *InfoParser) ![]u8 {
        if (!self.consume('"')) return error.NonStringElement;
        var out: std.ArrayListUnmanaged(u8) = .empty;
        errdefer out.deinit(self.allocator);

        while (self.peek()) |c| {
            self.pos += 1;
            if (c == '"') return try out.toOwnedSlice(self.allocator);
            if (c == '\\') {
                try self.parseEscape(&out);
            } else if (c == '\n' or c == '\r') {
                return error.UnterminatedString;
            } else {
                try out.append(self.allocator, c);
            }
        }
        return error.UnterminatedString;
    }

    /// Decode one Haskell `Read` string escape; the leading backslash has
    /// already been consumed.
    fn parseEscape(self: *InfoParser, out: *std.ArrayListUnmanaged(u8)) !void {
        const first = self.peek() orelse return error.UnterminatedString;
        switch (first) {
            '\\' => {
                self.pos += 1;
                try out.append(self.allocator, '\\');
            },
            '"' => {
                self.pos += 1;
                try out.append(self.allocator, '"');
            },
            '\'' => {
                self.pos += 1;
                try out.append(self.allocator, '\'');
            },
            'a' => {
                self.pos += 1;
                try out.append(self.allocator, 0x07);
            },
            'b' => {
                self.pos += 1;
                try out.append(self.allocator, 0x08);
            },
            'f' => {
                self.pos += 1;
                try out.append(self.allocator, 0x0c);
            },
            'n' => {
                self.pos += 1;
                try out.append(self.allocator, '\n');
            },
            'r' => {
                self.pos += 1;
                try out.append(self.allocator, '\r');
            },
            't' => {
                self.pos += 1;
                try out.append(self.allocator, '\t');
            },
            'v' => {
                self.pos += 1;
                try out.append(self.allocator, 0x0b);
            },
            '&' => {
                self.pos += 1;
            },
            'x' => {
                self.pos += 1;
                const codepoint = try self.parseRadix(16);
                try self.appendCodepoint(out, codepoint);
            },
            'o' => {
                self.pos += 1;
                const codepoint = try self.parseRadix(8);
                try self.appendCodepoint(out, codepoint);
            },
            '0'...'9' => {
                const codepoint = try self.parseRadix(10);
                try self.appendCodepoint(out, codepoint);
            },
            'A'...'Z' => {
                const start = self.pos;
                var max_len: usize = 0;
                while (max_len < 3 and
                    start + max_len < self.input.len and
                    (std.ascii.isUpper(self.input[start + max_len]) or
                        std.ascii.isDigit(self.input[start + max_len]))) : (max_len += 1)
                {}
                var len = max_len;
                while (len >= 2) : (len -= 1) {
                    const candidate = self.input[start .. start + len];
                    for (ascii_escapes) |entry| {
                        if (std.mem.eql(u8, candidate, entry.name)) {
                            self.pos = start + len;
                            try out.append(self.allocator, entry.value);
                            return;
                        }
                    }
                }
                return error.InvalidEscape;
            },
            else => return error.InvalidEscape,
        }
    }

    fn parseRadix(self: *InfoParser, base: u32) !u32 {
        var value: u32 = 0;
        var digits: usize = 0;
        while (self.peek()) |c| {
            const digit: u32 = switch (c) {
                '0'...'9' => c - '0',
                'a'...'f' => c - 'a' + 10,
                'A'...'F' => c - 'A' + 10,
                else => break,
            };
            if (digit >= base) break;
            if (value > (0x10ffff - digit) / base) return error.InvalidEscape;
            value = value * base + digit;
            self.pos += 1;
            digits += 1;
        }
        if (digits == 0) return error.InvalidEscape;
        return value;
    }

    fn appendCodepoint(
        self: *InfoParser,
        out: *std.ArrayListUnmanaged(u8),
        codepoint: u32,
    ) !void {
        if (codepoint > 0x10ffff or (codepoint >= 0xd800 and codepoint <= 0xdfff)) {
            return error.InvalidEscape;
        }
        var encoded: [4]u8 = undefined;
        const len = std.unicode.utf8Encode(@intCast(codepoint), &encoded) catch {
            return error.InvalidEscape;
        };
        try out.appendSlice(self.allocator, encoded[0..len]);
    }
};

/// Parse GHC's `--info` output, which Cabal reads via `reads` as one
/// `[(String, String)]` list followed only by whitespace.
fn parseInfo(allocator: std.mem.Allocator, input: []const u8) !Info {
    var parser: InfoParser = .{ .allocator = allocator, .input = input };
    try parser.skipWhitespace();
    if (!parser.consume('[')) return error.ExpectedListStart;
    try parser.skipWhitespace();

    var pairs: std.ArrayListUnmanaged(InfoPair) = .empty;
    errdefer {
        for (pairs.items) |pair| {
            allocator.free(pair.key);
            allocator.free(pair.value);
        }
        pairs.deinit(allocator);
    }

    if (parser.consume(']')) {
        try parser.skipWhitespace();
        if (parser.pos != input.len) return error.TrailingGarbage;
        return .{ .pairs = try pairs.toOwnedSlice(allocator) };
    }

    while (true) {
        try parser.skipWhitespace();
        if (!parser.consume('(')) return error.NonPairElement;

        try parser.skipWhitespace();
        var pending_key: ?[]u8 = null;
        errdefer if (pending_key) |key| allocator.free(key);
        pending_key = try parser.parseString();

        try parser.skipWhitespace();
        if (!parser.consume(',')) return error.MissingPairComma;

        try parser.skipWhitespace();
        var pending_value: ?[]u8 = null;
        errdefer if (pending_value) |value| allocator.free(value);
        pending_value = try parser.parseString();

        try parser.skipWhitespace();
        if (!parser.consume(')')) return error.MissingPairClose;

        try pairs.append(allocator, .{
            .key = pending_key.?,
            .value = pending_value.?,
        });
        pending_key = null;
        pending_value = null;

        try parser.skipWhitespace();
        if (parser.consume(']')) break;
        if (!parser.consume(',')) return error.MissingListSeparator;
    }

    try parser.skipWhitespace();
    if (parser.pos != input.len) return error.TrailingGarbage;
    return .{ .pairs = try pairs.toOwnedSlice(allocator) };
}

// ── Subprocess helpers ───────────────────────────────────────────────────────

const RhcResult = struct {
    stdout: []u8,
    stderr: []u8,
    term: process.Child.Term,

    fn deinit(self: RhcResult, allocator: std.mem.Allocator) void {
        allocator.free(self.stdout);
        allocator.free(self.stderr);
    }
};

/// Run `rhc <args...>` using the installed binary baked into the test module.
fn runRhc(allocator: std.mem.Allocator, args: []const []const u8) !RhcResult {
    var argv: std.ArrayListUnmanaged([]const u8) = .empty;
    defer argv.deinit(allocator);
    try argv.append(allocator, rhc_path);
    try argv.appendSlice(allocator, args);

    const result = try process.run(allocator, testing.io, .{ .argv = argv.items });
    return .{
        .stdout = result.stdout,
        .stderr = result.stderr,
        .term = result.term,
    };
}

/// True only for the exact pre-#1029 clap failure on `--numeric-version`.
/// Any other failure (including a partial/regressed GHC compatibility layer)
/// must fail the test instead of skipping.
fn isPre1029Rhc(stdout: []const u8, stderr: []const u8, term: process.Child.Term) bool {
    const code = switch (term) {
        .exited => |exit_code| exit_code,
        else => return false,
    };
    return code == 1 and
        stdout.len == 0 and
        std.mem.eql(u8, stderr, pre_1029_numeric_version_stderr);
}

fn expectProbeSuccess(result: RhcResult, label: []const u8) !void {
    const code = switch (result.term) {
        .exited => |exit_code| exit_code,
        else => {
            std.debug.print(
                "cabal probe: `{s}` terminated abnormally: {any}\nstderr:\n{s}\n",
                .{ label, result.term, result.stderr },
            );
            return error.TestUnexpectedResult;
        },
    };
    if (code != 0) {
        std.debug.print(
            "cabal probe: `{s}` exited with {d}\nstdout:\n{s}\nstderr:\n{s}\n",
            .{ label, code, result.stdout, result.stderr },
        );
        return error.TestUnexpectedResult;
    }
    if (result.stderr.len != 0) {
        std.debug.print(
            "cabal probe: `{s}` wrote to stderr:\n{s}\n",
            .{ label, result.stderr },
        );
        return error.TestUnexpectedResult;
    }
}

fn expectCompileSuccess(result: RhcResult, label: []const u8) !void {
    const code = switch (result.term) {
        .exited => |exit_code| exit_code,
        else => {
            std.debug.print(
                "cabal probe: `{s}` terminated abnormally: {any}\nstderr:\n{s}\n",
                .{ label, result.term, result.stderr },
            );
            return error.TestUnexpectedResult;
        },
    };
    if (code != 0) {
        std.debug.print(
            "cabal probe: `{s}` exited with {d}\nstdout:\n{s}\nstderr:\n{s}\n",
            .{ label, code, result.stdout, result.stderr },
        );
        return error.TestUnexpectedResult;
    }
}

// ── Pure fixture tests ───────────────────────────────────────────────────────

test "cabal probe: version shape validator" {
    try testing.expect(isValidVersion("0.1.0\n"));
    try testing.expect(isValidVersion("0.1.0"));
    try testing.expect(isValidVersion("9.100.3"));

    try testing.expect(!isValidVersion("v0.1"));
    try testing.expect(!isValidVersion("0.1.0 extra"));
    try testing.expect(!isValidVersion(""));
    try testing.expect(!isValidVersion("\n"));
    try testing.expect(!isValidVersion("0..1"));
    try testing.expect(!isValidVersion("0.1."));
    try testing.expect(!isValidVersion(".1"));
}

test "cabal probe: info parser accepts GHC fixture" {
    const fixture =
        \\[("Project name","The Glorious Glasgow Haskell Compilation System")
        \\,("Project version","9.6.4")
        \\,("Target platform","x86_64-linux")
        \\,("Escapes","say \"hi\" \\ and\nnext\tline")
        \\,("Empty","")
        \\]
        \\   
    ;

    var info = try parseInfo(testing.allocator, fixture);
    defer info.deinit(testing.allocator);

    try testing.expectEqual(@as(usize, 5), info.pairs.len);
    try testing.expectEqualStrings(
        "The Glorious Glasgow Haskell Compilation System",
        info.get("Project name").?,
    );
    try testing.expectEqualStrings("9.6.4", info.get("Project version").?);
    try testing.expectEqualStrings("x86_64-linux", info.get("Target platform").?);
    try testing.expectEqualStrings(
        "say \"hi\" \\ and\nnext\tline",
        info.get("Escapes").?,
    );
    try testing.expectEqualStrings("", info.get("Empty").?);
    try testing.expect(info.get("Missing") == null);
}

test "cabal probe: info parser accepts Haskell Read escapes" {
    const fixture =
        \\[("Hex","\x41\x42\&C")
        \\,("Named","\NUL\SOH\STX\ETX\EOT\ENQ\ACK\BEL\BS\HT\LF\VT\FF\CR\SO\SI\DLE\DC1\DC2\DC3\DC4\NAK\SYN\ETB\CAN\EM\SUB\ESC\FS\GS\RS\US\SP\DEL")
        \\,("Simple","\a\b\f\n\r\t\v\\\"\'")
        \\,("Decimal","\65\66")
        \\,("Octal","\o101\o102")
        \\,("EmptyEscape","a\&b")
        \\,("Unicode","\x263A")
        \\]
        \\
    ;

    var info = try parseInfo(testing.allocator, fixture);
    defer info.deinit(testing.allocator);

    try testing.expectEqual(@as(usize, 7), info.pairs.len);
    try testing.expectEqualStrings("ABC", info.get("Hex").?);
    const named = info.get("Named").?;
    try testing.expectEqual(@as(usize, 34), named.len);
    for (0..32) |index| {
        try testing.expectEqual(@as(u8, @intCast(index)), named[index]);
    }
    try testing.expectEqual(@as(u8, 0x20), named[32]);
    try testing.expectEqual(@as(u8, 0x7f), named[33]);
    try testing.expectEqualStrings(
        "\x07\x08\x0c\n\r\t\x0b\\\"'",
        info.get("Simple").?,
    );
    try testing.expectEqualStrings("AB", info.get("Decimal").?);
    try testing.expectEqualStrings("AB", info.get("Octal").?);
    try testing.expectEqualStrings("ab", info.get("EmptyEscape").?);
    try testing.expectEqualStrings("\xe2\x98\xba", info.get("Unicode").?);
}

test "cabal probe: info parser accepts empty list" {
    var info = try parseInfo(testing.allocator, "[]\n");
    defer info.deinit(testing.allocator);
    try testing.expectEqual(@as(usize, 0), info.pairs.len);
}

fn expectInfoParseError(input: []const u8, expected: anyerror) !void {
    if (parseInfo(testing.allocator, input)) |parsed| {
        var info = parsed;
        info.deinit(testing.allocator);
        return error.TestUnexpectedResult;
    } else |err| {
        try testing.expectEqual(expected, err);
    }
}

test "cabal probe: info parser rejects malformed fixtures" {
    try expectInfoParseError("[(\"a\",\"b\")", error.MissingListSeparator);
    try expectInfoParseError("[(\"a\",\"b\")] junk", error.TrailingGarbage);
    try expectInfoParseError("[(\"a\",\"b)]", error.UnterminatedString);
    try expectInfoParseError("[(\"a\",\"b\"), 42]", error.NonPairElement);
    try expectInfoParseError("[(\"a\", 42)]", error.NonStringElement);
    try expectInfoParseError("[(\"a\",\"b\\q\")]", error.InvalidEscape);
    try expectInfoParseError("[(\"a\",\"b\\x\")]", error.InvalidEscape);
    try expectInfoParseError("[(\"a\",\"b\\o9\")]", error.InvalidEscape);
    try expectInfoParseError("[(\"a\",\"b\\NOPE\")]", error.InvalidEscape);
    try expectInfoParseError("[(\"a\",\"b\\x110000\")]", error.InvalidEscape);
    try expectInfoParseError("[(\"a\",\"b\\99999999\")]", error.InvalidEscape);
    try expectInfoParseError("[(\"a\",\"b\\", error.UnterminatedString);
    try expectInfoParseError("", error.ExpectedListStart);
}

test "cabal probe: supported-languages validator" {
    const good =
        "Haskell2010\n" ++
        "NoImplicitPrelude\n" ++
        "OverloadedStrings\n" ++
        "ScopedTypeVariables\n" ++
        "TypeApplications\n";
    try testing.expect(validateLanguages(good));
    try testing.expect(validateLanguages(
        "Haskell2010\nNoImplicitPrelude\nOverloadedStrings\nScopedTypeVariables\nTypeApplications",
    ));

    try testing.expect(!validateLanguages(""));
    try testing.expect(!validateLanguages("\n"));
    try testing.expect(!validateLanguages(
        "Haskell98\nNoImplicitPrelude\nOverloadedStrings\nScopedTypeVariables\nTypeApplications\n",
    ));
    try testing.expect(!validateLanguages(
        "Haskell2010\nNoImplicitPrelude\nOverloaded Strings\nScopedTypeVariables\nTypeApplications\n",
    ));
    try testing.expect(!validateLanguages(
        "Haskell2010\nNoImplicitPrelude\nOverloaded-Strings\nScopedTypeVariables\nTypeApplications\n",
    ));
    try testing.expect(!validateLanguages(
        "Haskell2010\nNoImplicitPrelude\nOverloadedStrings\nScopedTypeVariables\n",
    ));
    try testing.expect(!validateLanguages(
        "Haskell2010\n\nNoImplicitPrelude\nOverloadedStrings\nScopedTypeVariables\nTypeApplications\n",
    ));
}

test "cabal probe: show-options validator" {
    try testing.expect(validateShowOptions("-XHaskell2010\n-XNoImplicitPrelude\n-O2\n"));
    try testing.expect(validateShowOptions("--make\n-package-env=-\n"));

    try testing.expect(!validateShowOptions(""));
    try testing.expect(!validateShowOptions("\n"));
    try testing.expect(!validateShowOptions("-XHaskell2010 -O2\n"));
    try testing.expect(!validateShowOptions("Haskell2010\n"));
    try testing.expect(!validateShowOptions("-\n"));
    try testing.expect(!validateShowOptions("-XHaskell2010\n\n-O2\n"));
}

test "cabal probe: pre-1029 skip gate is exact" {
    const exact_stderr = "Invalid argument '--numeric-version'\n";
    try testing.expect(isPre1029Rhc("", exact_stderr, .{ .exited = 1 }));
    try testing.expect(!isPre1029Rhc("", exact_stderr, .{ .exited = 0 }));
    try testing.expect(!isPre1029Rhc("", exact_stderr, .{ .exited = 2 }));
    try testing.expect(!isPre1029Rhc("0.1.0\n", exact_stderr, .{ .exited = 1 }));
    try testing.expect(!isPre1029Rhc("", "error: Invalid argument '--numeric-version'\n", .{ .exited = 1 }));
    try testing.expect(!isPre1029Rhc("", "Invalid argument '--make'\n", .{ .exited = 1 }));
}

// ── Integration probes ───────────────────────────────────────────────────────

test "cabal probe: query sequence against rhc" {
    const version_result = try runRhc(testing.allocator, &.{"--numeric-version"});
    defer version_result.deinit(testing.allocator);
    if (isPre1029Rhc(version_result.stdout, version_result.stderr, version_result.term)) {
        return error.SkipZigTest;
    }
    try expectProbeSuccess(version_result, "rhc --numeric-version");
    try testing.expect(isValidVersion(version_result.stdout));

    const languages_result = try runRhc(
        testing.allocator,
        &.{ "-package-env=-", "--supported-languages" },
    );
    defer languages_result.deinit(testing.allocator);
    try expectProbeSuccess(
        languages_result,
        "rhc -package-env=- --supported-languages",
    );
    try testing.expect(validateLanguages(languages_result.stdout));

    const info_result = try runRhc(
        testing.allocator,
        &.{ "-package-env=-", "--info" },
    );
    defer info_result.deinit(testing.allocator);
    try expectProbeSuccess(info_result, "rhc -package-env=- --info");
    var info = try parseInfo(testing.allocator, info_result.stdout);
    defer info.deinit(testing.allocator);

    for (required_info_keys) |key| {
        if (info.get(key) == null) {
            std.debug.print(
                "cabal probe: --info missing required key '{s}'\noutput:\n{s}\n",
                .{ key, info_result.stdout },
            );
            return error.TestUnexpectedResult;
        }
    }
    for (capability_info_keys) |key| {
        const value = info.get(key).?;
        if (!(std.mem.eql(u8, value, "YES") or std.mem.eql(u8, value, "NO"))) {
            std.debug.print(
                "cabal probe: --info capability '{s}' is '{s}', expected YES or NO\n",
                .{ key, value },
            );
            return error.TestUnexpectedResult;
        }
    }

    const numeric_version = std.mem.trimEnd(u8, version_result.stdout, "\r\n");
    try testing.expectEqualStrings(
        numeric_version,
        info.get("Project version").?,
    );
    try testing.expectEqualStrings("NO", info.get("Support Backpack").?);
    try testing.expectEqualStrings("YES", info.get("Uses unit IDs").?);

    const global_db_result = try runRhc(testing.allocator, &.{"--print-global-package-db"});
    defer global_db_result.deinit(testing.allocator);
    try expectProbeSuccess(global_db_result, "rhc --print-global-package-db");
    try testing.expect(validatePathOutput(global_db_result.stdout));

    const libdir_result = try runRhc(testing.allocator, &.{"--print-libdir"});
    defer libdir_result.deinit(testing.allocator);
    try expectProbeSuccess(libdir_result, "rhc --print-libdir");
    try testing.expect(validatePathOutput(libdir_result.stdout));

    const show_options_result = try runRhc(testing.allocator, &.{"--show-options"});
    defer show_options_result.deinit(testing.allocator);
    try expectProbeSuccess(show_options_result, "rhc --show-options");
    try testing.expect(validateShowOptions(show_options_result.stdout));
}

test "cabal probe: --make simple executable smoke" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    const gate_result = try runRhc(arena, &.{"--numeric-version"});
    if (isPre1029Rhc(gate_result.stdout, gate_result.stderr, gate_result.term)) {
        return error.SkipZigTest;
    }
    try expectProbeSuccess(gate_result, "rhc --numeric-version");

    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(testing.io, "dist/build");
    try tmp.dir.createDirPath(testing.io, "dist/package.conf.inplace");

    const main_source =
        \\module Main where
        \\
        \\main :: IO ()
        \\main = putStrLn "rhc-cabal-probe"
        \\
    ;
    try tmp.dir.writeFile(testing.io, .{
        .sub_path = "Main.hs",
        .data = main_source,
    });

    const tmp_path_z = try std.Io.Dir.realPathFileAlloc(tmp.dir, testing.io, ".", arena);
    const tmp_root = try arena.dupe(u8, tmp_path_z);
    const build_dir = try std.fs.path.join(arena, &.{ tmp_root, "dist", "build" });
    const main_path = try std.fs.path.join(arena, &.{ tmp_root, "Main.hs" });
    const exe_path = try std.fs.path.join(arena, &.{ build_dir, "rhc-cabal-probe" });
    const include_dir = try std.fmt.allocPrint(arena, "-i{s}", .{tmp_root});

    const compile_result = try runRhc(arena, &.{
        "--make",
        "-package-env=-",
        "-hide-all-packages",
        "-package",
        "base",
        "-this-unit-id",
        "rhc-cabal-probe-0.1.0",
        "-O0",
        "-outputdir",
        build_dir,
        "-odir",
        build_dir,
        "-hidir",
        build_dir,
        "-stubdir",
        build_dir,
        "-i",
        include_dir,
        "-XHaskell2010",
        "-fbuilding-cabal-package",
        "-clear-package-db",
        "-global-package-db",
        "-no-user-package-db",
        "-Wmissing-home-modules",
        "-v0",
        main_path,
        "-o",
        exe_path,
    });
    try expectCompileSuccess(compile_result, "rhc --make (Cabal simple executable)");

    // User output directory must hold only user artifacts and the executable:
    // no boot-package directories or boot-module files (#1034).
    try tmp.dir.access(testing.io, "dist/build/Main.rhi", .{});
    try tmp.dir.access(testing.io, "dist/build/Main.bc", .{});
    var build_dir_handle = try tmp.dir.openDir(testing.io, "dist/build", .{ .iterate = true });
    defer build_dir_handle.close(testing.io);
    var entry_it = build_dir_handle.iterate();
    while (try entry_it.next(testing.io)) |entry| {
        try testing.expect(entry.kind != .directory);
        try testing.expect(!std.mem.eql(u8, entry.name, "Prelude.rhi"));
        try testing.expect(!std.mem.eql(u8, entry.name, "Prelude.bc"));
    }

    const run_argv = [_][]const u8{exe_path};
    const run_result = try process.run(arena, testing.io, .{ .argv = &run_argv });
    const code = switch (run_result.term) {
        .exited => |exit_code| exit_code,
        else => {
            std.debug.print(
                "cabal probe: compiled smoke executable terminated abnormally: {any}\nstderr:\n{s}\n",
                .{ run_result.term, run_result.stderr },
            );
            return error.TestUnexpectedResult;
        },
    };
    if (code != 0) {
        std.debug.print(
            "cabal probe: compiled smoke executable exited with {d}\nstdout:\n{s}\nstderr:\n{s}\n",
            .{ code, run_result.stdout, run_result.stderr },
        );
        return error.TestUnexpectedResult;
    }
    try testing.expectEqualStrings("rhc-cabal-probe\n", run_result.stdout);
}
