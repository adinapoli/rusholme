//! Token-driven ANSI highlighting for pretty-printed Haskell output.
//!
//! This module is deliberately CLI-only: it runs the frontend lexer over the
//! rendered text and wraps token spans in ANSI SGR sequences. Keeping it
//! separate from `frontend/pretty.zig` preserves byte-identical plain output
//! and golden determinism.

const std = @import("std");
const lexer = @import("../frontend/lexer.zig");
const span_mod = @import("../diagnostics/span.zig");
const Token = lexer.Token;
const SourcePos = span_mod.SourcePos;

/// Highlight category for a token.
///
/// Comments and pragmas are intentionally absent: the lexer skips comments
/// and the AST pretty-printer never emits pragmas, so neither can reach the
/// highlighter from `rhc parse`. A future raw-source highlighter would add a
/// comment category here.
pub const Style = enum {
    keyword,
    literal,
    constructor,
    operator,
};

// ANSI SGR palette, matching src/diagnostics/terminal.zig conventions.
const ansi_keyword = "\x1b[1;34m";
const ansi_literal = "\x1b[1;33m";
const ansi_constructor = "\x1b[1;36m";
const ansi_operator = "\x1b[1;35m";
const ansi_reset = "\x1b[0m";

fn ansiForStyle(style: Style) []const u8 {
    return switch (style) {
        .keyword => ansi_keyword,
        .literal => ansi_literal,
        .constructor => ansi_constructor,
        .operator => ansi_operator,
    };
}

/// Map a lexer token to its highlight category, or `null` for tokens that
/// stay uncoloured (identifiers, delimiters, layout, EOF, errors).
pub fn styleForToken(tok: Token) ?Style {
    return switch (tok) {
        .kw_module,
        .kw_where,
        .kw_import,
        .kw_qualified,
        .kw_as,
        .kw_hiding,
        .kw_let,
        .kw_in,
        .kw_case,
        .kw_of,
        .kw_if,
        .kw_then,
        .kw_else,
        .kw_do,
        .kw_data,
        .kw_type,
        .kw_newtype,
        .kw_class,
        .kw_instance,
        .kw_deriving,
        .kw_default,
        .kw_foreign,
        .kw_LANGUAGE,
        .kw_forall,
        .kw_infixl,
        .kw_infixr,
        .kw_infix,
        => .keyword,

        .lit_integer, .lit_float, .lit_char, .lit_string => .literal,

        .conid, .consym => .constructor,

        .varsym,
        .dotdot,
        .dcolon,
        .equals,
        .backslash,
        .pipe,
        .arrow_right,
        .arrow_left,
        .at,
        .tilde,
        .darrow,
        .minus,
        .bang,
        .dot,
        => .operator,

        // Not produced by the AST pretty-printer (see `Style`). Kept
        // explicitly uncoloured for an exhaustive token switch.
        .pragma_open,
        .pragma_close,
        .line_comment,
        .block_comment,
        .pragma,
        => null,

        .varid,
        .open_brace,
        .close_brace,
        .semi,
        .v_open_brace,
        .v_close_brace,
        .v_semi,
        .open_paren,
        .close_paren,
        .open_bracket,
        .close_bracket,
        .comma,
        .underscore,
        .backtick,
        .eof,
        .lex_error,
        => null,
    };
}

/// Monotonic `(byte offset, line, column)` cursor mirroring the lexer's
/// byte-oriented position tracking. Any backwards or out-of-range target is
/// treated as a mapping failure so the caller can fall back to plain text.
const Cursor = struct {
    pos: usize = 0,
    line: u32 = 1,
    column: u32 = 1,

    fn offsetOf(self: *Cursor, target: SourcePos, text: []const u8) !usize {
        if (target.line < self.line or
            (target.line == self.line and target.column < self.column))
        {
            return error.FallbackToPlain;
        }

        while (self.pos < text.len and
            (self.line < target.line or
                (self.line == target.line and self.column < target.column)))
        {
            const c = text[self.pos];
            self.pos += 1;
            if (c == '\n') {
                self.line += 1;
                self.column = 1;
            } else {
                self.column += 1;
            }
        }

        if (self.line != target.line or self.column != target.column) {
            return error.FallbackToPlain;
        }
        return self.pos;
    }
};

fn highlightInto(
    allocator: std.mem.Allocator,
    out: *std.ArrayListUnmanaged(u8),
    text: []const u8,
) !void {
    // All lexer allocations (e.g. unescaped `lit_string` payloads) live in a
    // scratch arena and are released wholesale when highlighting finishes.
    // `Token.deinit` is intentionally not called: `lex_error` payloads are
    // static string literals, and the arena covers every owned payload.
    var scratch = std.heap.ArenaAllocator.init(allocator);
    defer scratch.deinit();

    var lx = lexer.Lexer.init(scratch.allocator(), text, 1);
    var cursor = Cursor{};
    var copied: usize = 0;

    while (true) {
        const located = lx.nextToken();
        const tok = located.token;
        if (std.meta.activeTag(tok) == .eof) break;
        if (std.meta.activeTag(tok) == .lex_error) return error.FallbackToPlain;

        const start_off = try cursor.offsetOf(located.span.start, text);
        const end_off = try cursor.offsetOf(located.span.end, text);
        if (start_off < copied or end_off < start_off or end_off > text.len) {
            return error.FallbackToPlain;
        }

        try out.appendSlice(allocator, text[copied..start_off]);
        if (styleForToken(tok)) |style| {
            try out.appendSlice(allocator, ansiForStyle(style));
            try out.appendSlice(allocator, text[start_off..end_off]);
            try out.appendSlice(allocator, ansi_reset);
        } else {
            try out.appendSlice(allocator, text[start_off..end_off]);
        }
        copied = end_off;
    }

    try out.appendSlice(allocator, text[copied..]);
}

/// Render `text` with ANSI-styled tokens. Returns a newly allocated slice
/// owned by `allocator`. Falls back to a plain copy if the lexer reports an
/// error or token spans cannot be mapped monotonically.
pub fn highlight(allocator: std.mem.Allocator, text: []const u8) ![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    highlightInto(allocator, &out, text) catch |err| {
        out.deinit(allocator);
        if (err == error.FallbackToPlain) {
            return allocator.dupe(u8, text);
        }
        return err;
    };
    return out.toOwnedSlice(allocator) catch |err| {
        out.deinit(allocator);
        return err;
    };
}

test "cli highlight: styles keywords constructors literals and operators with ANSI" {
    const input = "module M where\n\nimport Data.List\n\nf :: Int -> Int\nf x = x + 1\n\ns = \"hello\"\n";
    const expected =
        "\x1b[1;34mmodule\x1b[0m \x1b[1;36mM\x1b[0m \x1b[1;34mwhere\x1b[0m\n\n" ++
        "\x1b[1;34mimport\x1b[0m \x1b[1;36mData.List\x1b[0m\n\n" ++
        "f \x1b[1;35m::\x1b[0m \x1b[1;36mInt\x1b[0m \x1b[1;35m->\x1b[0m \x1b[1;36mInt\x1b[0m\n" ++
        "f x \x1b[1;35m=\x1b[0m x \x1b[1;35m+\x1b[0m \x1b[1;33m1\x1b[0m\n\n" ++
        "s \x1b[1;35m=\x1b[0m \x1b[1;33m\"hello\"\x1b[0m\n";

    const out = try highlight(std.testing.allocator, input);
    defer std.testing.allocator.free(out);
    try std.testing.expectEqualStrings(expected, out);
}

test "cli highlight: leaves identifiers and delimiters uncoloured" {
    const input = "f (x, y)\n";
    const out = try highlight(std.testing.allocator, input);
    defer std.testing.allocator.free(out);
    try std.testing.expectEqualStrings(input, out);
}

test "cli highlight: styleForToken maps every token category" {
    try std.testing.expectEqual(@as(?Style, .keyword), styleForToken(.kw_module));
    try std.testing.expectEqual(@as(?Style, .keyword), styleForToken(.kw_where));
    try std.testing.expectEqual(@as(?Style, .literal), styleForToken(.{ .lit_integer = 1 }));
    try std.testing.expectEqual(@as(?Style, .literal), styleForToken(.{ .lit_string = "s" }));
    try std.testing.expectEqual(@as(?Style, .constructor), styleForToken(.{ .conid = "Int" }));
    try std.testing.expectEqual(@as(?Style, .constructor), styleForToken(.{ .consym = ":" }));
    try std.testing.expectEqual(@as(?Style, .operator), styleForToken(.{ .varsym = "+" }));
    try std.testing.expectEqual(@as(?Style, .operator), styleForToken(.dcolon));
    try std.testing.expectEqual(@as(?Style, .operator), styleForToken(.arrow_right));
    // Comments and pragmas never appear in rendered AST output.
    try std.testing.expectEqual(@as(?Style, null), styleForToken(.{ .line_comment = "-- hi" }));
    try std.testing.expectEqual(@as(?Style, null), styleForToken(.{ .block_comment = "{- hi -}" }));
    try std.testing.expectEqual(@as(?Style, null), styleForToken(.{ .pragma = "LANGUAGE GADTs" }));
    try std.testing.expectEqual(@as(?Style, null), styleForToken(.pragma_open));
    try std.testing.expectEqual(@as(?Style, null), styleForToken(.pragma_close));
    try std.testing.expectEqual(@as(?Style, null), styleForToken(.{ .varid = "x" }));
    try std.testing.expectEqual(@as(?Style, null), styleForToken(.open_paren));
    try std.testing.expectEqual(@as(?Style, null), styleForToken(.close_paren));
    try std.testing.expectEqual(@as(?Style, null), styleForToken(.semi));
    try std.testing.expectEqual(@as(?Style, null), styleForToken(.eof));
}

test "cli highlight: list syntax with identifiers does not fall back to plain" {
    const ty = "f :: [Int] -> [Int]\n";
    const ty_expected = "f \x1b[1;35m::\x1b[0m [\x1b[1;36mInt\x1b[0m] \x1b[1;35m->\x1b[0m [\x1b[1;36mInt\x1b[0m]\n";
    const ty_out = try highlight(std.testing.allocator, ty);
    defer std.testing.allocator.free(ty_out);
    try std.testing.expectEqualStrings(ty_expected, ty_out);

    const expr = "xs = [x]\n";
    const expr_expected = "xs \x1b[1;35m=\x1b[0m [x]\n";
    const expr_out = try highlight(std.testing.allocator, expr);
    defer std.testing.allocator.free(expr_out);
    try std.testing.expectEqualStrings(expr_expected, expr_out);
}

test "cli highlight: numeric escape sequences keep spans aligned" {
    const input = "x = \"\\195\\169\"\ny = \"\\NUL\"\n";
    const expected =
        "x \x1b[1;35m=\x1b[0m \x1b[1;33m\"\\195\\169\"\x1b[0m\n" ++
        "y \x1b[1;35m=\x1b[0m \x1b[1;33m\"\\NUL\"\x1b[0m\n";
    const out = try highlight(std.testing.allocator, input);
    defer std.testing.allocator.free(out);
    try std.testing.expectEqualStrings(expected, out);
}

test "cli highlight: empty input returns empty output" {
    const out = try highlight(std.testing.allocator, "");
    defer std.testing.allocator.free(out);
    try std.testing.expectEqualStrings("", out);
}

test "cli highlight: lexer error falls back to plain text" {
    const input = "x = \"unterminated";
    const out = try highlight(std.testing.allocator, input);
    defer std.testing.allocator.free(out);
    try std.testing.expectEqualStrings(input, out);
    try std.testing.expect(std.mem.indexOfScalar(u8, out, 0x1b) == null);
}
