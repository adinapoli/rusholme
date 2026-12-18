//! Recursive descent parser for Haskell source code.
//!
//! The Parser consumes a layout-processed token stream and builds an AST.
//! It supports lookahead, error recovery, and integrates with the
//! diagnostic infrastructure for structured error reporting.

const std = @import("std");
const lexer_mod = @import("lexer.zig");
const layout_mod = @import("layout.zig");
const ast_mod = @import("ast.zig");
const span_mod = @import("../diagnostics/span.zig");
const diag_mod = @import("../diagnostics/diagnostic.zig");

const Token = lexer_mod.Token;
const LocatedToken = lexer_mod.LocatedToken;
const LayoutProcessor = layout_mod.LayoutProcessor;
const Lexer = lexer_mod.Lexer;
const SourceSpan = span_mod.SourceSpan;
const SourcePos = span_mod.SourcePos;
const Diagnostic = diag_mod.Diagnostic;
const DiagnosticCollector = diag_mod.DiagnosticCollector;

/// Tag type for comparing tokens without caring about payloads.
const TokenTag = std.meta.Tag(Token);

const max_loop_iterations: usize = 10_000;

/// The result of parsing a parenthesised operator name: its spelling and
/// whether it was a `consym` (constructor operator, e.g. `(:)`).
const ParsedOperator = struct {
    name: []const u8,
    is_constructor: bool,
};

pub const ParseError = error{
    UnexpectedToken,
    UnexpectedEOF,
    InvalidSyntax,
} || std.mem.Allocator.Error;

/// Recursive descent parser for Haskell.
///
/// Wraps a `LayoutProcessor` (which wraps a `Lexer`), providing lookahead,
/// consumption helpers, and error recovery. Parse methods return AST nodes
/// or `ParseError`.
pub const Parser = struct {
    /// Options that configure how a parser instance interprets source.
    ///
    /// `default_extensions` are treated as if they were the first
    /// `{-# LANGUAGE ... #-}` pragmas in every module parsed by this
    /// instance: the module's `language_extensions` set is seeded with them
    /// and file pragmas are unioned on top.  This is how CLI `-X` flags are
    /// injected into the parser without mutating module source.
    pub const ParseOptions = struct {
        default_extensions: std.EnumSet(ast_mod.LanguageExtension) = std.EnumSet(ast_mod.LanguageExtension).initEmpty(),
    };

    allocator: std.mem.Allocator,
    layout: *LayoutProcessor,
    diagnostics: *DiagnosticCollector,
    parse_options: ParseOptions = .{},

    /// Lookahead buffer. Tokens are pulled from the layout processor
    /// on demand and buffered here for arbitrary lookahead.
    lookahead: std.ArrayListUnmanaged(LocatedToken) = .empty,

    /// Span of the last successfully consumed token.
    last_span: SourceSpan,

    /// Fixity environment for operator precedence parsing.
    /// Maps operator names to their precedence and associativity.
    /// Keys are owned (heap-duped) strings freed on deinit.
    fixity_env: std.StringHashMap(ast_mod.FixityInfo),

    /// Default fixity for operators without a declaration (Haskell 2010 §4.4.2).
    const default_fixity = ast_mod.FixityInfo{ .precedence = 9, .fixity = .InfixL };

    /// Returns true if the token tag represents an operator.
    pub fn isOpTag(tag: TokenTag) bool {
        return tag == .varsym or tag == .consym or tag == .bang or tag == .dot or tag == .minus;
    }

    /// Extracts the operator name string from a token representing an operator.
    pub fn getOpName(tok: Token) []const u8 {
        return switch (tok) {
            .varsym => |s| s,
            .consym => |s| s,
            .bang => "!",
            .dot => ".",
            .minus => "-",
            else => unreachable,
        };
    }

    /// Returns true if the token tag is a contextual keyword that is only
    /// reserved in import declarations and acts as a regular variable name
    /// elsewhere. In Haskell 2010 §2.4, `as`, `qualified`, and `hiding`
    /// are NOT in the reservedid list — they are special identifiers used
    /// only in import syntax.
    pub fn isContextualVarId(tag: TokenTag) bool {
        return tag == .kw_as or tag == .kw_qualified or tag == .kw_hiding;
    }

    /// Extracts the variable name string from a contextual keyword token.
    /// Requires: `isContextualVarId(std.meta.activeTag(tok))` is true.
    pub fn contextualVarIdName(tok: Token) []const u8 {
        return switch (tok) {
            .kw_as => "as",
            .kw_qualified => "qualified",
            .kw_hiding => "hiding",
            else => unreachable,
        };
    }

    pub fn init(
        allocator: std.mem.Allocator,
        layout: *LayoutProcessor,
        diagnostics: *DiagnosticCollector,
    ) ParseError!Parser {
        return initWithOptions(allocator, layout, diagnostics, .{});
    }

    /// Create a parser with explicit options (e.g. default extensions
    /// injected by the driver).
    pub fn initWithOptions(
        allocator: std.mem.Allocator,
        layout: *LayoutProcessor,
        diagnostics: *DiagnosticCollector,
        options: ParseOptions,
    ) ParseError!Parser {
        var parser = Parser{
            .allocator = allocator,
            .layout = layout,
            .diagnostics = diagnostics,
            .parse_options = options,
            .last_span = SourceSpan.init(
                SourcePos.init(1, 1, 1),
                SourcePos.init(1, 1, 1),
            ),
            .fixity_env = std.StringHashMap(ast_mod.FixityInfo).init(allocator),
        };

        try parser.initBuiltInFixities();

        return parser;
    }

    pub fn deinit(self: *Parser) void {
        var it = self.fixity_env.keyIterator();
        while (it.next()) |key| {
            self.allocator.free(key.*);
        }
        self.fixity_env.deinit();

        for (self.lookahead.items) |tok| {
            tok.token.deinit(self.allocator);
        }
        self.lookahead.deinit(self.allocator);
    }

    // ── Fixity environment ─────────────────────────────────────────────

    /// Haskell 2010 Prelude fixity declarations (Report §9, PreludeList).
    fn initBuiltInFixities(self: *Parser) ParseError!void {
        // infixr 9  .
        try self.registerFixity(".", .InfixR, 9);
        // infixl 9  !!
        try self.registerFixity("!!", .InfixL, 9);
        // infixr 8  ^, ^^, **
        try self.registerFixity("^", .InfixR, 8);
        try self.registerFixity("^^", .InfixR, 8);
        try self.registerFixity("**", .InfixR, 8);
        // infixl 7  *, /
        try self.registerFixity("*", .InfixL, 7);
        try self.registerFixity("/", .InfixL, 7);
        // infixl 6  +, -
        try self.registerFixity("+", .InfixL, 6);
        try self.registerFixity("-", .InfixL, 6);
        // infixr 5  :, ++
        try self.registerFixity(":", .InfixR, 5);
        try self.registerFixity("++", .InfixR, 5);
        // infix  4  ==, /=, <, <=, >=, >
        try self.registerFixity("==", .InfixN, 4);
        try self.registerFixity("/=", .InfixN, 4);
        try self.registerFixity("<", .InfixN, 4);
        try self.registerFixity("<=", .InfixN, 4);
        try self.registerFixity(">", .InfixN, 4);
        try self.registerFixity(">=", .InfixN, 4);
        // infixr 3  &&
        try self.registerFixity("&&", .InfixR, 3);
        // infixr 2  ||
        try self.registerFixity("||", .InfixR, 2);
        // infixl 1  >>, >>=
        try self.registerFixity(">>", .InfixL, 1);
        try self.registerFixity(">>=", .InfixL, 1);
        // infixr 1  =<<
        try self.registerFixity("=<<", .InfixR, 1);
        // infixr 0  $, $!
        try self.registerFixity("$", .InfixR, 0);
        try self.registerFixity("$!", .InfixR, 0);
    }

    /// Register an operator's fixity in the environment.
    /// If the operator already exists, the old entry is replaced and its
    /// heap-duped key is freed.
    fn registerFixity(self: *Parser, op: []const u8, fixity: ast_mod.Fixity, precedence: u8) ParseError!void {
        const info = ast_mod.FixityInfo{ .precedence = precedence, .fixity = fixity };

        // If the key already exists, free the old key and reuse the slot.
        if (self.fixity_env.getEntry(op)) |entry| {
            entry.value_ptr.* = info;
            return;
        }

        const key = try self.allocator.dupe(u8, op);
        errdefer self.allocator.free(key);
        try self.fixity_env.put(key, info);
    }

    /// Look up fixity for an operator. Returns null if not registered.
    fn getFixity(self: *Parser, op: []const u8) ?ast_mod.FixityInfo {
        return self.fixity_env.get(op);
    }

    // ── Lookahead ──────────────────────────────────────────────────────

    /// Ensure at least `n` tokens are in the lookahead buffer.
    fn fillLookahead(self: *Parser, n: usize) !void {
        while (self.lookahead.items.len < n) {
            const tok = try self.layout.nextToken();
            try self.lookahead.append(self.allocator, tok);
        }
    }

    /// Peek at the current token without consuming it.
    pub fn peek(self: *Parser) !LocatedToken {
        try self.fillLookahead(1);
        return self.lookahead.items[0];
    }

    /// Peek at the token `offset` positions ahead (0 = current).
    pub fn peekAt(self: *Parser, offset: usize) !LocatedToken {
        try self.fillLookahead(offset + 1);
        return self.lookahead.items[offset];
    }

    /// Peek at the tag of the current token.
    pub fn peekTag(self: *Parser) !TokenTag {
        return std.meta.activeTag((try self.peek()).token);
    }

    /// Check if the current token matches the given tag.
    pub fn check(self: *Parser, tag: TokenTag) !bool {
        return (try self.peekTag()) == tag;
    }

    /// Check if the current token is EOF.
    pub fn atEnd(self: *Parser) !bool {
        return try self.check(.eof);
    }

    // ── Consumption ────────────────────────────────────────────────────

    /// Consume and return the current token unconditionally.
    pub fn advance(self: *Parser) !LocatedToken {
        try self.fillLookahead(1);
        const tok = self.lookahead.orderedRemove(0);
        self.last_span = tok.span;
        return tok;
    }

    /// Consume the current token if it matches `tag`. Returns the token
    /// on success, null on mismatch (does not consume or emit an error).
    pub fn match(self: *Parser, tag: TokenTag) !?LocatedToken {
        if (try self.check(tag)) {
            return try self.advance();
        }
        return null;
    }

    /// Consume the current token, asserting it matches `tag`.
    /// On mismatch, emits a diagnostic and returns `ParseError.UnexpectedToken`.
    pub fn expect(self: *Parser, tag: TokenTag) ParseError!LocatedToken {
        if (try self.check(tag)) {
            return try self.advance();
        }
        const got = try self.peek();
        var buf: [128]u8 = undefined;
        const msg = switch (got.token) {
            .lex_error => |lex_msg| std.fmt.bufPrint(&buf, "{s}", .{
                lex_msg,
            }) catch "lexical error",
            else => std.fmt.bufPrint(&buf, "expected {s}, got {s}", .{
                @tagName(tag),
                @tagName(std.meta.activeTag(got.token)),
            }) catch "unexpected token",
        };
        try self.emitErrorMsg(got.span, msg);
        return error.UnexpectedToken;
    }

    /// Consume a virtual or explicit open brace.
    pub fn expectOpenBrace(self: *Parser) ParseError!LocatedToken {
        if (try self.check(.v_open_brace)) return try self.advance();
        if (try self.check(.open_brace)) return try self.advance();
        const got = try self.peek();
        try self.emitErrorMsg(got.span, "expected '{' or layout block");
        return error.UnexpectedToken;
    }

    /// Consume a virtual or explicit close brace.
    pub fn expectCloseBrace(self: *Parser) ParseError!LocatedToken {
        if (try self.check(.v_close_brace)) return try self.advance();
        if (try self.check(.close_brace)) return try self.advance();
        const got = try self.peek();
        try self.emitErrorMsg(got.span, "expected '}' or end of layout block");
        return error.UnexpectedToken;
    }

    /// Consume a virtual or explicit semicolon.
    pub fn expectSemi(self: *Parser) ParseError!LocatedToken {
        if (try self.check(.v_semi)) return try self.advance();
        if (try self.check(.semi)) return try self.advance();
        const got = try self.peek();
        try self.emitErrorMsg(got.span, "expected ';' or newline at same indentation");
        return error.UnexpectedToken;
    }

    /// Check if the current token is a semicolon (virtual or explicit).
    pub fn checkSemi(self: *Parser) !bool {
        const tag = try self.peekTag();
        return tag == .v_semi or tag == .semi;
    }

    /// Check if the current token is a close brace (virtual or explicit).
    pub fn checkCloseBrace(self: *Parser) !bool {
        const tag = try self.peekTag();
        return tag == .v_close_brace or tag == .close_brace;
    }

    /// Consume a semicolon if present. Returns true if consumed.
    pub fn matchSemi(self: *Parser) !bool {
        if (try self.checkSemi()) {
            _ = try self.advance();
            return true;
        }
        return false;
    }

    /// Consume a varid token and return its string payload.
    pub fn expectVarId(self: *Parser) ParseError!struct { name: []const u8, span: SourceSpan } {
        const tok = try self.expect(.varid);
        return .{ .name = tok.token.varid, .span = tok.span };
    }

    /// Consume a conid token and return its string payload.
    pub fn expectConId(self: *Parser) ParseError!struct { name: []const u8, span: SourceSpan } {
        const tok = try self.expect(.conid);
        return .{ .name = tok.token.conid, .span = tok.span };
    }

    // ── Combinators ────────────────────────────────────────────────────

    /// Parse zero or more items using `parseFn`, stopping when the
    /// current token doesn't match what `parseFn` expects (it must
    /// return null to signal "no match").
    pub fn many(
        self: *Parser,
        comptime T: type,
        parseFn: *const fn (*Parser) ParseError!?T,
    ) ParseError![]const T {
        var items: std.ArrayListUnmanaged(T) = .empty;
        while (true) {
            const item = try parseFn(self) orelse break;
            try items.append(self.allocator, item);
        }
        return items.toOwnedSlice(self.allocator);
    }

    /// Parse one or more items.
    pub fn many1(
        self: *Parser,
        comptime T: type,
        parseFn: *const fn (*Parser) ParseError!?T,
    ) ParseError![]const T {
        var items: std.ArrayListUnmanaged(T) = .empty;
        const first = try parseFn(self) orelse {
            const got = try self.peek();
            try self.emitErrorMsg(got.span, "expected at least one item");
            return error.UnexpectedToken;
        };
        try items.append(self.allocator, first);
        while (true) {
            const item = try parseFn(self) orelse break;
            try items.append(self.allocator, item);
        }
        return items.toOwnedSlice(self.allocator);
    }

    /// Parse items separated by a delimiter token tag.
    /// Returns an empty slice if no items match.
    pub fn sepBy(
        self: *Parser,
        comptime T: type,
        parseFn: *const fn (*Parser) ParseError!?T,
        sep: TokenTag,
    ) ParseError![]const T {
        var items: std.ArrayListUnmanaged(T) = .empty;
        const first = try parseFn(self) orelse return items.toOwnedSlice(self.allocator);
        try items.append(self.allocator, first);
        while (try self.match(sep) != null) {
            const item = try parseFn(self) orelse {
                const got = try self.peek();
                try self.emitErrorMsg(got.span, "expected item after separator");
                return error.UnexpectedToken;
            };
            try items.append(self.allocator, item);
        }
        return items.toOwnedSlice(self.allocator);
    }

    /// Parse items separated by a delimiter, requiring at least one.
    pub fn sepBy1(
        self: *Parser,
        comptime T: type,
        parseFn: *const fn (*Parser) ParseError!?T,
        sep: TokenTag,
    ) ParseError![]const T {
        var items: std.ArrayListUnmanaged(T) = .empty;
        const first = try parseFn(self) orelse {
            const got = try self.peek();
            try self.emitErrorMsg(got.span, "expected at least one item");
            return error.UnexpectedToken;
        };
        try items.append(self.allocator, first);
        while (try self.match(sep) != null) {
            const item = try parseFn(self) orelse {
                const got = try self.peek();
                try self.emitErrorMsg(got.span, "expected item after separator");
                return error.UnexpectedToken;
            };
            try items.append(self.allocator, item);
        }
        return items.toOwnedSlice(self.allocator);
    }

    /// Parse items separated by semicolons (virtual or explicit) within
    /// braces (virtual or explicit). This is the core combinator for
    /// layout-delimited blocks like `where { decl; decl; ... }`.
    pub fn layoutBlock(
        self: *Parser,
        comptime T: type,
        parseFn: *const fn (*Parser) ParseError!?T,
    ) ParseError![]const T {
        _ = try self.expectOpenBrace();
        var items: std.ArrayListUnmanaged(T) = .empty;

        var fuel: usize = max_loop_iterations;
        while (true) {
            if (fuel == 0) {
                try self.emitErrorMsg(try self.currentSpan(), "parser loop limit exceeded in layout block");
                return error.InvalidSyntax;
            }
            fuel -= 1;

            if (try self.checkCloseBrace()) break;
            if (try self.atEnd()) break;

            const item = try parseFn(self) orelse break;
            try items.append(self.allocator, item);

            // Consume trailing semicolons
            var semi_fuel: usize = max_loop_iterations;
            while (try self.matchSemi()) {
                if (semi_fuel == 0) {
                    try self.emitErrorMsg(try self.currentSpan(), "parser loop limit exceeded parsing semicolons");
                    return error.InvalidSyntax;
                }
                semi_fuel -= 1;
            }
        }

        _ = try self.expectCloseBrace();
        return items.toOwnedSlice(self.allocator);
    }

    // ── Error recovery ─────────────────────────────────────────────────

    /// Skip tokens until we reach a synchronization point: a semicolon,
    /// close brace, or EOF. Used for error recovery to skip past a
    /// malformed declaration and resume parsing the next one.
    pub fn synchronize(self: *Parser) !void {
        var fuel: usize = max_loop_iterations;
        while (true) {
            if (fuel == 0) {
                // If we've skipped 10,000 tokens trying to synchronize, just stop
                // to avoid hanging.
                return;
            }
            fuel -= 1;

            const tag = try self.peekTag();
            switch (tag) {
                .semi, .v_semi, .close_brace, .v_close_brace, .eof => return,
                else => {
                    const tok = try self.advance();
                    tok.token.deinit(self.allocator);
                },
            }
        }
    }

    // ── Span helpers ───────────────────────────────────────────────────

    /// Create a span from `start` to the end of the last consumed token.
    pub fn spanFrom(self: *Parser, start: SourceSpan) SourceSpan {
        return start.merge(self.last_span);
    }

    /// Get the span of the current (not yet consumed) token.
    pub fn currentSpan(self: *Parser) !SourceSpan {
        return (try self.peek()).span;
    }

    // ── Diagnostics ────────────────────────────────────────────────────

    fn emitErrorMsg(self: *Parser, span_val: SourceSpan, message: []const u8) !void {
        const owned_msg = try self.allocator.dupe(u8, message);
        try self.diagnostics.emit(self.allocator, Diagnostic{
            .severity = .@"error",
            .code = .parse_error,
            .span = span_val,
            .message = owned_msg,
        });
    }

    // ── Module parsing ─────────────────────────────────────────────────

    /// Merge multi-equation function bindings that were parsed as separate declarations.
    ///
    /// In Haskell, a function with multiple equations like:
    ///   not True = False
    ///   not False = True
    /// is a single declaration. Our parser initially creates separate
    /// `FunBind` declarations for each equation; this function merges them.
    fn mergeFunBinds(self: *Parser, decls: []ast_mod.Decl) error{OutOfMemory}![]ast_mod.Decl {
        var result: std.ArrayListUnmanaged(ast_mod.Decl) = .empty;
        errdefer result.deinit(self.allocator);

        // Map from function name to its index in result
        var seen: std.StringHashMapUnmanaged(usize) = .empty;
        defer seen.deinit(self.allocator);

        for (decls) |decl| {
            switch (decl) {
                .FunBind => |fb| {
                    if (seen.get(fb.name)) |idx| {
                        // Merge equations into existing FunBind
                        const existing = &result.items[idx].FunBind;
                        const old_equations = existing.equations;
                        var new_equations = try self.allocator.alloc(ast_mod.Match, old_equations.len + fb.equations.len);
                        @memcpy(new_equations[0..old_equations.len], old_equations);
                        @memcpy(new_equations[old_equations.len..], fb.equations);
                        existing.equations = new_equations;
                        self.allocator.free(old_equations);
                        // Free the incoming equations slice (but not the equations themselves)
                        self.allocator.free(fb.equations);
                        // Extend span to cover all equations
                        existing.span = existing.span.merge(fb.span);
                    } else {
                        // New function binding
                        const idx_in_result = result.items.len;
                        try result.append(self.allocator, decl);
                        try seen.put(self.allocator, fb.name, idx_in_result);
                    }
                },
                else => {
                    try result.append(self.allocator, decl);
                },
            }
        }

        return try result.toOwnedSlice(self.allocator);
    }

    /// Skip a single `{-# ... #-}` pragma block without interpreting it.
    ///
    /// Pragmas at the top of a file (e.g. `{-# OPTIONS_GHC ... #-}`) are
    /// transparent to the layout algorithm and to most parse rules. When the
    /// parser encounters a `pragma_open` token in a position where a
    /// declaration or import is expected, it calls this helper to consume the
    /// entire pragma and move on.
    fn skipPragma(self: *Parser) ParseError!void {
        _ = try self.expect(.pragma_open);
        var fuel: usize = max_loop_iterations;
        while (fuel > 0) : (fuel -= 1) {
            if (try self.check(.pragma_close)) {
                _ = try self.advance();
                return;
            }
            if (try self.atEnd()) return;
            const t = try self.advance();
            t.token.deinit(self.allocator);
        }
    }

    /// If the upcoming pragma is an instance overlap pragma
    /// (`{-# OVERLAPPING #-}`, `{-# OVERLAPPABLE #-}`, `{-# OVERLAPS #-}`),
    /// consume the whole pragma and return its mode.  Otherwise leave the
    /// token stream untouched and return `null` (the caller then handles the
    /// pragma generically via `skipPragma`).
    fn tryParseOverlapPragma(self: *Parser) ParseError!?ast_mod.OverlapMode {
        if (!try self.check(.pragma_open)) return null;
        // The pragma keyword (`OVERLAPPING` etc.) lexes as a `conid`.
        const kw_tok = try self.peekAt(1);
        const kw = switch (std.meta.activeTag(kw_tok.token)) {
            .conid => kw_tok.token.conid,
            else => return null,
        };
        const mode: ast_mod.OverlapMode = if (std.mem.eql(u8, kw, "OVERLAPPING"))
            .overlapping
        else if (std.mem.eql(u8, kw, "OVERLAPPABLE"))
            .overlappable
        else if (std.mem.eql(u8, kw, "OVERLAPS"))
            .overlaps
        else
            return null;
        // Consume `{-# OVERLAPPING ... #-}` in full.
        try self.skipPragma();
        return mode;
    }

    /// Parse a single `{-# LANGUAGE Ext1, Ext2 ... #-}` pragma.
    ///
    /// Returns an EnumSet with the recognised extensions. `CPP` emits an
    /// error diagnostic (with span) because rhc does not run a C preprocessor;
    /// any other unrecognised extension name emits a warning diagnostic.
    /// If the pragma is not a LANGUAGE pragma, returns an empty set and
    /// consumes the pragma without interpreting it.
    fn parseLangPragma(self: *Parser) ParseError!std.EnumSet(ast_mod.LanguageExtension) {
        _ = try self.expect(.pragma_open);

        var extensions = std.EnumSet(ast_mod.LanguageExtension).initEmpty();

        // Check if this is a LANGUAGE pragma
        if (try self.check(.kw_LANGUAGE)) {
            _ = try self.advance(); // consume LANGUAGE

            // Parse comma-separated extension names until pragma_close
            while (!try self.check(.pragma_close) and !try self.atEnd()) {
                const ext_tok = try self.peek();
                const ext_name: []const u8 = switch (std.meta.activeTag(ext_tok.token)) {
                    .varid => blk: {
                        _ = try self.advance();
                        break :blk ext_tok.token.varid;
                    },
                    .conid => blk: {
                        _ = try self.advance();
                        break :blk ext_tok.token.conid;
                    },
                    else => {
                        // Unexpected token in pragma — skip and continue
                        const t = try self.advance();
                        t.token.deinit(self.allocator);
                        _ = try self.match(.comma);
                        continue;
                    },
                };

                // Map extension name to enum
                if (std.mem.eql(u8, ext_name, "CPP")) {
                    // CPP requests a preprocessing pass before lexing, which
                    // rhc deliberately does not implement (#1036). Reject it
                    // explicitly instead of treating it as a harmless
                    // unrecognised extension.
                    try self.emitErrorMsg(
                        ext_tok.span,
                        "CPP preprocessing is not supported: rhc does not run a C preprocessor",
                    );
                } else if (std.meta.stringToEnum(ast_mod.LanguageExtension, ext_name)) |ext| {
                    extensions.insert(ext);
                } else {
                    // Unrecognised extension — emit warning
                    const msg = try std.fmt.allocPrint(self.allocator, "unrecognised LANGUAGE extension: {s}", .{ext_name});
                    try self.diagnostics.emit(self.allocator, Diagnostic{
                        .severity = .warning,
                        .code = .parse_error,
                        .span = ext_tok.span,
                        .message = msg,
                    });
                }

                // Consume comma if present
                _ = try self.match(.comma);
            }
        } else {
            // Not a LANGUAGE pragma — skip remaining tokens
            var fuel: usize = max_loop_iterations;
            while (fuel > 0) : (fuel -= 1) {
                if (try self.check(.pragma_close)) break;
                if (try self.atEnd()) return extensions;
                const t = try self.advance();
                t.token.deinit(self.allocator);
            }
        }

        _ = try self.expect(.pragma_close);
        return extensions;
    }

    /// Parse a complete Haskell module.
    ///
    /// ```
    /// module  ->  [pragmas] (module modid [exports] where body | body)
    /// pragmas -> { pragma }
    /// body    ->  { impdecls ; topdecls }
    /// ```
    ///
    /// LANGUAGE pragmas may appear before the `module` keyword or after `where`.
    pub fn parseModule(self: *Parser) ParseError!ast_mod.Module {
        const start = try self.currentSpan();

        var module_name: []const u8 = "Main";
        var exports: ?[]const ast_mod.ExportSpec = null;
        var language_extensions = self.parse_options.default_extensions;

        // Parse any leading pragmas BEFORE the module keyword.
        // In Haskell, {-# LANGUAGE ... #-} may appear at the very top of the file.
        while (try self.check(.pragma_open)) {
            const exts = try self.parseLangPragma();
            language_extensions.setUnion(exts);
        }
        while (try self.matchSemi()) {}

        if (try self.check(.kw_module)) {
            _ = try self.advance(); // consume 'module'
            const name_tok = try self.expect(.conid);
            module_name = name_tok.token.conid;
            if (try self.check(.open_paren)) {
                exports = try self.parseExportList();
            }
            _ = try self.expect(.kw_where);
        }

        // Parse body: { impdecls ; topdecls }
        _ = try self.expectOpenBrace();

        var imports: std.ArrayListUnmanaged(ast_mod.ImportDecl) = .empty;
        var decls: std.ArrayListUnmanaged(ast_mod.Decl) = .empty;

        // Parse any pragmas after `where` (inside the layout block).
        while (try self.matchSemi()) {}
        while (try self.check(.pragma_open)) {
            const exts = try self.parseLangPragma();
            language_extensions.setUnion(exts);
            while (try self.matchSemi()) {}
        }

        // Parse imports (they come first)
        while (try self.check(.kw_import)) {
            const imp = try self.parseImportDecl();
            try imports.append(self.allocator, imp);
            while (try self.matchSemi()) {}
            // Skip any pragmas between imports (these are not collected as they
            // appear after the module header; GHC also ignores them for LANGUAGE).
            while (try self.check(.pragma_open)) {
                try self.skipPragma();
                while (try self.matchSemi()) {}
            }
        }

        // Parse top-level declarations
        while (true) {
            if (try self.checkCloseBrace()) break;
            if (try self.atEnd()) break;

            // Skip pragmas that appear between top-level declarations.
            if (try self.check(.pragma_open)) {
                try self.skipPragma();
                while (try self.matchSemi()) {}
                continue;
            }

            const decl = self.parseTopDecl() catch |err| switch (err) {
                error.UnexpectedToken, error.InvalidSyntax => {
                    try self.synchronize();
                    while (try self.matchSemi()) {}
                    continue;
                },
                else => return err,
            };
            if (decl) |d| {
                try decls.append(self.allocator, d);
            }
            while (try self.matchSemi()) {}
        }

        _ = try self.expectCloseBrace();

        // Merge multi-equation function bindings
        const merged_decls = try self.mergeFunBinds(try decls.toOwnedSlice(self.allocator));

        return ast_mod.Module{
            .module_name = module_name,
            .exports = exports,
            .imports = try imports.toOwnedSlice(self.allocator),
            .declarations = merged_decls,
            .language_extensions = language_extensions,
            .span = self.spanFrom(start),
        };
    }

    // ── Export list ────────────────────────────────────────────────────

    fn parseExportList(self: *Parser) ParseError![]const ast_mod.ExportSpec {
        _ = try self.expect(.open_paren);
        var specs: std.ArrayListUnmanaged(ast_mod.ExportSpec) = .empty;

        while (true) {
            if (try self.check(.close_paren)) break;

            const spec = try self.parseExportSpec();
            try specs.append(self.allocator, spec);

            if (try self.match(.comma) == null) break;
        }

        _ = try self.expect(.close_paren);
        return specs.toOwnedSlice(self.allocator);
    }

    fn parseExportSpec(self: *Parser) ParseError!ast_mod.ExportSpec {
        // module ModName
        if (try self.check(.kw_module)) {
            _ = try self.advance();
            const name_tok = try self.expect(.conid);
            return .{ .Module = name_tok.token.conid };
        }
        // ConId (..)  or  ConId
        if (try self.check(.conid)) {
            const tok = try self.advance();
            if (try self.check(.open_paren)) {
                _ = try self.advance();
                _ = try self.expect(.dotdot);
                _ = try self.expect(.close_paren);
                return .{ .Type = .{ .name = tok.token.conid, .with_constructors = true } };
            }
            return .{ .Con = tok.token.conid };
        }
        // varid
        if (try self.check(.varid)) {
            const tok = try self.advance();
            return .{ .Var = tok.token.varid };
        }
        // ( varsym ) or ( consym ) or ( - ) — operator export
        // Haskell 2010 §5.2: exports include operator names in parentheses.
        if (try self.check(.open_paren)) {
            _ = try self.advance();
            const op = try self.parseParenOperator("in export list");
            return if (op.is_constructor)
                .{ .Con = op.name }
            else
                .{ .Var = op.name };
        }
        const got = try self.peek();
        try self.emitErrorMsg(got.span, "expected export specification");
        return error.UnexpectedToken;
    }

    // ── Import declarations ────────────────────────────────────────────

    fn parseImportDecl(self: *Parser) ParseError!ast_mod.ImportDecl {
        const start = (try self.expect(.kw_import)).span;
        const qualified = (try self.match(.kw_qualified)) != null;
        const name_tok = try self.expect(.conid);

        var as_alias: ?[]const u8 = null;
        if (try self.match(.kw_as) != null) {
            const alias_tok = try self.expect(.conid);
            as_alias = alias_tok.token.conid;
        }

        var specs: ?ast_mod.ImportSpecs = null;
        const is_hiding = (try self.match(.kw_hiding)) != null;
        if (is_hiding or try self.check(.open_paren)) {
            specs = try self.parseImportSpecs(is_hiding);
        }

        return ast_mod.ImportDecl{
            .module_name = name_tok.token.conid,
            .qualified = qualified,
            .as_alias = as_alias,
            .specs = specs,
            .span = self.spanFrom(start),
        };
    }

    fn parseImportSpecs(self: *Parser, hiding: bool) ParseError!ast_mod.ImportSpecs {
        _ = try self.expect(.open_paren);
        var items: std.ArrayListUnmanaged(ast_mod.ImportSpec) = .empty;

        while (true) {
            if (try self.check(.close_paren)) break;

            const tag = try self.peekTag();
            if (tag == .varid) {
                const tok = try self.advance();
                try items.append(self.allocator, .{ .Var = tok.token.varid });
            } else if (tag == .conid) {
                const tok = try self.advance();
                const sub = try self.parseTyConSub();
                try items.append(self.allocator, .{ .TyCon = .{
                    .name = tok.token.conid,
                    .sub = sub,
                } });
            } else if (tag == .open_paren) {
                // ( op ) — operator import (`+`, `>>=`, `:`, `-`, `!`, `.`).
                // A `consym` names a data constructor operator, so it must
                // arrive as `.Con` (not `.Var`) for ImportFilter to see it.
                _ = try self.advance();
                const op = try self.parseParenOperator("in import list");
                try items.append(self.allocator, if (op.is_constructor)
                    .{ .Con = op.name }
                else
                    .{ .Var = op.name });
            } else {
                break;
            }

            if (try self.match(.comma) == null) break;
        }

        _ = try self.expect(.close_paren);
        return ast_mod.ImportSpecs{
            .hiding = hiding,
            .items = try items.toOwnedSlice(self.allocator),
        };
    }

    /// Parse the operator symbol inside a parenthesised operator name:
    /// `(varsym)` / `(consym)` / `(-)` / `(!)` / `(.)`.  The opening paren
    /// has already been consumed; consumes the operator and its closing paren.
    fn parseParenOperator(self: *Parser, context: []const u8) ParseError!ParsedOperator {
        const op_tok = try self.peek();
        const is_constructor = std.meta.activeTag(op_tok.token) == .consym;
        const op_name: []const u8 = switch (std.meta.activeTag(op_tok.token)) {
            .varsym => blk: {
                _ = try self.advance();
                break :blk op_tok.token.varsym;
            },
            .consym => blk: {
                _ = try self.advance();
                break :blk op_tok.token.consym;
            },
            .minus => blk: {
                _ = try self.advance();
                break :blk "-";
            },
            .bang => blk: {
                _ = try self.advance();
                break :blk "!";
            },
            .dot => blk: {
                _ = try self.advance();
                break :blk ".";
            },
            else => {
                const msg = try std.fmt.allocPrint(
                    self.allocator,
                    "expected operator symbol {s}",
                    .{context},
                );
                try self.emitErrorMsg(op_tok.span, msg);
                return error.UnexpectedToken;
            },
        };
        _ = try self.expect(.close_paren);
        return .{ .name = op_name, .is_constructor = is_constructor };
    }

    /// Parse an optional sub-import after a type constructor or class in an
    /// import spec: `(..)` → `.All`, `(C1, C2)` / `(m1, m2)` → `.Named [...]`,
    /// missing → `.None`.  Implements #823.
    ///
    /// Invalid import-spec diagnostics and source spans are tracked in:
    /// https://github.com/adinapoli/rusholme/issues/991
    fn parseTyConSub(self: *Parser) ParseError!ast_mod.TyConSub {
        if (!(try self.check(.open_paren))) return .None;
        _ = try self.advance();
        if (try self.check(.dotdot)) {
            _ = try self.advance();
            _ = try self.expect(.close_paren);
            return .All;
        }
        // Comma-separated list of constructor names (conids), class method
        // names (varids), or parenthesised operator methods (`(>>=)`) —
        // possibly empty (`T()` means "type with no constructors/methods",
        // legal in Haskell 2010).
        var cons: std.ArrayListUnmanaged([]const u8) = .empty;
        errdefer cons.deinit(self.allocator);
        while (true) {
            if (try self.check(.close_paren)) break;
            const tag = try self.peekTag();
            if (tag == .conid) {
                const c = try self.advance();
                try cons.append(self.allocator, c.token.conid);
            } else if (tag == .varid) {
                const m = try self.advance();
                try cons.append(self.allocator, m.token.varid);
            } else if (tag == .open_paren) {
                _ = try self.advance();
                const op = try self.parseParenOperator("in import sublist");
                try cons.append(self.allocator, op.name);
            } else {
                const got = try self.peek();
                try self.emitErrorMsg(got.span, "expected constructor or method name in import sublist");
                return error.UnexpectedToken;
            }
            if (try self.match(.comma) == null) break;
        }
        _ = try self.expect(.close_paren);
        return .{ .Named = try cons.toOwnedSlice(self.allocator) };
    }

    // ── Top-level declarations ─────────────────────────────────────────

    fn parseTopDecl(self: *Parser) ParseError!?ast_mod.Decl {
        const tag = try self.peekTag();
        return switch (tag) {
            .kw_foreign => try self.parseForeignDecl(),
            .kw_data => try self.parseDataDecl(),
            .kw_newtype => try self.parseNewtypeDecl(),
            .kw_type => try self.parseTypeAliasDecl(),
            .kw_class => try self.parseClassDecl(),
            .kw_instance => try self.parseInstanceDecl(),
            .kw_default => try self.parseDefaultDecl(),
            .kw_infixl, .kw_infixr, .kw_infix => try self.parseFixityDecl(),
            .varid => try self.parseValueDecl(),
            .open_paren => try self.parseValueDecl(),
            // Bang pattern binding: !y = expr (pattern binding with strictness)
            .bang => {
                return try self.parsePatBindDecl();
            },
            .varsym => {
                const tok = try self.peek();
                try self.emitErrorMsg(tok.span, "expected declaration");
                return error.UnexpectedToken;
            },
            // Patterns starting with conid: Just x = expr
            .conid => {
                // Could be a pattern binding or function binding
                // Let's check if this should be handled as PatBind
                return try self.parsePatBindDecl();
            },
            // Wildcard binding: _ = expr
            .underscore => try self.parsePatBindDecl(),
            // Literal pattern binding: 42 = expr
            .lit_integer, .lit_char, .lit_string => try self.parsePatBindDecl(),
            // Negative literal pattern: -42 = expr
            .minus => try self.parsePatBindDecl(),
            // List pattern binding: [x] = expr
            .open_bracket => try self.parsePatBindDecl(),
            .eof, .v_close_brace, .close_brace => null,
            else => {
                const got = try self.peek();
                try self.emitErrorMsg(got.span, "expected declaration");
                return error.UnexpectedToken;
            },
        };
    }

    // ── Value declarations (type sigs and bindings) ────────────────────

    /// Parse a value-level declaration. This handles both type signatures
    /// and function/pattern bindings by lookahead:
    ///   - `name :: type`         → TypeSig
    ///   - `name pats = expr`     → FunBind
    ///   - `( op ) :: type`       → TypeSig for operator (varsym or consym)
    ///   - `( op ) pats = expr`   → FunBind for operator (varsym or consym)
    fn parseValueDecl(self: *Parser) ParseError!?ast_mod.Decl {
        // Check for operator declaration: ( varsym-or-consym ) ...
        // Haskell 2010 §4.4.2: funlhs → ( op ) apat*
        if (try self.check(.open_paren)) {
            const tok1 = try self.peekAt(1);
            const tag1 = std.meta.activeTag(tok1.token);
            const is_op = Parser.isOpTag(tag1);
            if (is_op) {
                const tok2 = try self.peekAt(2);
                if (std.meta.activeTag(tok2.token) == .close_paren) {
                    const start = (try self.peek()).span;
                    _ = try self.advance(); // (
                    const op_tok = try self.advance(); // operator
                    _ = try self.advance(); // )
                    const op_name = Parser.getOpName(op_tok.token);

                    // Type signature: ( op ) :: type
                    if (try self.check(.dcolon)) {
                        _ = try self.advance();
                        const ty = try self.parseType();
                        return .{ .TypeSig = .{
                            .names = try self.allocSlice([]const u8, &.{op_name}),
                            .type = ty,
                            .span = self.spanFrom(start),
                        } };
                    }

                    // Function binding: ( op ) pat* = rhs [where ...]
                    var patterns: std.ArrayListUnmanaged(ast_mod.Pattern) = .empty;
                    while (true) {
                        const pat = try self.tryParseArgPattern() orelse break;
                        try patterns.append(self.allocator, pat);
                    }
                    const rhs = try self.parseRhs();
                    const where_clause = try self.parseWhereClause();
                    const eq = ast_mod.Match{
                        .patterns = try patterns.toOwnedSlice(self.allocator),
                        .rhs = rhs,
                        .where_clause = where_clause,
                        .span = self.spanFrom(start),
                    };
                    return .{ .FunBind = .{
                        .name = op_name,
                        .equations = try self.allocSlice(ast_mod.Match, &.{eq}),
                        .span = self.spanFrom(start),
                    } };
                }
            }
        }

        // ── Not an ( op ) form. If we still have open_paren, it's a pattern binding.
        // (Haskell 2010 §4.4.3: funlhs → pat varop pat).
        // Fallback to PatBindDecl which handles: (x:xs) ++ ys = ...
        if (try self.check(.open_paren)) {
            return try self.parsePatBindDecl();
        }

        const start = try self.currentSpan();
        const name_tok = try self.expect(.varid);
        const name = name_tok.token.varid;

        // Type signature: name :: type
        if (try self.check(.dcolon) or (try self.check(.consym) and std.mem.eql(u8, (try self.peek()).token.consym, "::"))) {
            _ = try self.advance(); // consume ::
            const ty = try self.parseType();
            return .{ .TypeSig = .{
                .names = try self.allocSlice([]const u8, &.{name}),
                .type = ty,
                .span = self.spanFrom(start),
            } };
        }

        // Infix function definition: pat1 varop pat2 = rhs
        // (Haskell 2010 §4.4.3: funlhs → pat varop pat)
        // varop is either a backtick-quoted name or a varsym/consym directly.
        // Detected by: varid already consumed, next token is backtick, varsym, or consym.
        const next_for_infix = try self.peek();
        const next_tag = std.meta.activeTag(next_for_infix.token);
        if (next_tag == .backtick or Parser.isOpTag(next_tag)) {
            // Special case: "!" is a bang pattern, not an infix operator
            if (next_tag == .bang) {
                // This is a strict argument pattern: foo !x = ..., not infix
                // Fall through to the regular function binding case below
            } else {
                // The already-consumed varid is the left-hand argument pattern.
                const lhs_pat = ast_mod.Pattern{ .Var = .{ .name = name, .span = name_tok.span } };

                const fn_name: []const u8 = switch (next_tag) {
                    .backtick => blk: {
                        _ = try self.advance(); // consume opening backtick
                        const fn_name_tok = try self.peek();
                        const n: []const u8 = switch (std.meta.activeTag(fn_name_tok.token)) {
                            .varid => inner: {
                                _ = try self.advance();
                                break :inner fn_name_tok.token.varid;
                            },
                            .conid => inner: {
                                _ = try self.advance();
                                break :inner fn_name_tok.token.conid;
                            },
                            else => {
                                try self.emitErrorMsg(fn_name_tok.span, "expected function name in backtick infix definition");
                                return error.UnexpectedToken;
                            },
                        };
                        _ = try self.expect(.backtick); // consume closing backtick
                        break :blk n;
                    },
                    .varsym => inner: {
                        _ = try self.advance();
                        break :inner next_for_infix.token.varsym;
                    },
                    .consym => inner: {
                        _ = try self.advance();
                        break :inner next_for_infix.token.consym;
                    },
                    .bang => inner: {
                        _ = try self.advance();
                        break :inner "!";
                    },
                    .dot => inner: {
                        _ = try self.advance();
                        break :inner ".";
                    },
                    .minus => inner: {
                        _ = try self.advance();
                        break :inner "-";
                    },
                    else => unreachable,
                };

                // Parse the right-hand argument pattern.
                const rhs_pat = try self.parseArgPattern();

                const rhs = try self.parseRhs();
                const where_clause = try self.parseWhereClause();

                const eq = ast_mod.Match{
                    .patterns = try self.allocSlice(ast_mod.Pattern, &.{ lhs_pat, rhs_pat }),
                    .rhs = rhs,
                    .where_clause = where_clause,
                    .span = self.spanFrom(start),
                };

                return .{ .FunBind = .{
                    .name = fn_name,
                    .equations = try self.allocSlice(ast_mod.Match, &.{eq}),
                    .span = self.spanFrom(start),
                } };
            }
        }

        // Function binding: name [patterns] = expr [where ...]
        // or guarded: name [patterns] | guard = expr
        // Each argument is an apat (Haskell 2010 §3.17.2): an atomic pattern
        // optionally followed by @apat (as-pattern).
        var patterns: std.ArrayListUnmanaged(ast_mod.Pattern) = .empty;
        while (true) {
            const pat = try self.tryParseArgPattern() orelse break;
            try patterns.append(self.allocator, pat);
        }

        const rhs = try self.parseRhs();
        const where_clause = try self.parseWhereClause();

        const eq = ast_mod.Match{
            .patterns = try patterns.toOwnedSlice(self.allocator),
            .rhs = rhs,
            .where_clause = where_clause,
            .span = self.spanFrom(start),
        };

        return .{ .FunBind = .{
            .name = name,
            .equations = try self.allocSlice(ast_mod.Match, &.{eq}),
            .span = self.spanFrom(start),
        } };
    }

    fn parseRhs(self: *Parser) ParseError!ast_mod.Rhs {
        if (try self.check(.pipe)) {
            return try self.parseGuardedRhs();
        }
        _ = try self.expect(.equals);
        const expr = try self.parseExpr();
        return .{ .UnGuarded = expr };
    }

    fn parseGuardedRhs(self: *Parser) ParseError!ast_mod.Rhs {
        var arms: std.ArrayListUnmanaged(ast_mod.GuardedRhs) = .empty;
        while (try self.check(.pipe)) {
            _ = try self.advance(); // consume |
            const guard_list = try self.parseGuardList();
            _ = try self.expect(.equals);
            const rhs_expr = try self.parseExpr();
            try arms.append(self.allocator, .{
                .guards = guard_list,
                .rhs = rhs_expr,
            });
        }
        return .{ .Guarded = try arms.toOwnedSlice(self.allocator) };
    }

    /// Parse a pattern binding: `pat = expr` or `pat | guards = expr`.
    /// This is used for let bindings where the left-hand side is a pattern
    /// (e.g., `let !x = expr` or `let (Just y) = expr`).
    fn parsePatBindDecl(self: *Parser) ParseError!ast_mod.Decl {
        const start = try self.currentSpan();
        const pat = try self.parsePattern();

        // Haskell 2010 §4.4.3: funlhs → pat varop pat
        // If the pattern is an InfixCon whose operator is a variable-level
        // operator (not starting with ':'), this is actually an infix function
        // definition, e.g. `True && x = x` defines `(&&)`.
        // Constructor operators (starting with ':') remain as pattern bindings.
        if (pat == .InfixCon and !isConOp(pat.InfixCon.con.name)) {
            const rhs = try self.parseRhs();
            const where_clause = try self.parseWhereClause();
            const eq = ast_mod.Match{
                .patterns = try self.allocSlice(ast_mod.Pattern, &.{
                    pat.InfixCon.left.*,
                    pat.InfixCon.right.*,
                }),
                .rhs = rhs,
                .where_clause = where_clause,
                .span = self.spanFrom(start),
            };
            return .{ .FunBind = .{
                .name = pat.InfixCon.con.name,
                .equations = try self.allocSlice(ast_mod.Match, &.{eq}),
                .span = self.spanFrom(start),
            } };
        }

        const rhs = if (try self.check(.pipe)) blk: {
            const guard_list = try self.parseGuardList();
            _ = try self.expect(.equals);
            const rhs_expr = try self.parseExpr();
            const guards = try self.allocator.alloc(ast_mod.GuardedRhs, 1);
            guards[0] = .{
                .guards = guard_list,
                .rhs = rhs_expr,
            };
            break :blk ast_mod.Rhs{ .Guarded = guards };
        } else blk: {
            _ = try self.expect(.equals);
            const expr = try self.parseExpr();
            break :blk ast_mod.Rhs{ .UnGuarded = expr };
        };

        const where_clause = try self.parseWhereClause();

        return .{ .PatBind = .{
            .pattern = pat,
            .rhs = rhs,
            .where_clause = where_clause,
            .span = self.spanFrom(start),
        } };
    }

    /// Returns true if the given operator name is a constructor operator
    /// (starts with ':'). In Haskell 2010, constructor operators are consyms
    /// that begin with ':', e.g. `:`, `:.`, `:<>`.
    fn isConOp(name: []const u8) bool {
        return name.len > 0 and name[0] == ':';
    }

    /// Parse a guarded case alternative RHS: `| g1, g2, ... -> expr`.
    ///
    /// Case alternatives use `->` as the separator rather than `=`
    /// (Haskell 2010 §3.13).
    fn parseGuardedAltRhs(self: *Parser) ParseError!ast_mod.Rhs {
        var arms: std.ArrayListUnmanaged(ast_mod.GuardedRhs) = .empty;
        while (try self.check(.pipe)) {
            _ = try self.advance(); // consume |
            const guard_list = try self.parseGuardList();
            _ = try self.expect(.arrow_right);
            const rhs_expr = try self.parseExpr();
            try arms.append(self.allocator, .{
                .guards = guard_list,
                .rhs = rhs_expr,
            });
        }
        return .{ .Guarded = try arms.toOwnedSlice(self.allocator) };
    }

    /// Parse a comma-separated list of guard conditions: `g1, g2, g3`.
    ///
    /// Each condition is either a pattern guard (`pat <- expr`) or an
    /// expression guard (boolean expression).
    ///
    /// We disambiguate using lookahead after parsing an expression:
    ///   - `<-` → pattern guard
    ///   - otherwise → expression guard
    ///
    /// Haskell 2010 §3.13, §4.4.2.
    fn parseGuardList(self: *Parser) ParseError![]const ast_mod.Guard {
        var guards: std.ArrayListUnmanaged(ast_mod.Guard) = .empty;

        // Parse first guard
        const expr_or_pat = try self.parseExpr();
        const first_guard = try self.parseGuardFromExpr(expr_or_pat);
        try guards.append(self.allocator, first_guard);

        // Parse additional comma-separated guards
        while (try self.match(.comma) != null) {
            const g_expr_or_pat = try self.parseExpr();
            const g = try self.parseGuardFromExpr(g_expr_or_pat);
            try guards.append(self.allocator, g);
        }

        return guards.toOwnedSlice(self.allocator);
    }

    /// Parse a single guard after parsing its left part as an expression.
    ///
    /// The expression may represent a pattern (followed by `<-`) or a
    /// boolean guard (not followed by `<-`).
    fn parseGuardFromExpr(self: *Parser, expr_or_pat: ast_mod.Expr) ParseError!ast_mod.Guard {
        if (try self.check(.arrow_left)) {
            _ = try self.advance(); // consume '<-'
            const guard_expr = try self.parseExpr();
            // Convert the expression to a pattern (same approach as in parseQualifier)
            const guard_pat = try self.exprToPattern(expr_or_pat);
            return .{ .PatGuard = .{ .pattern = guard_pat, .expr = guard_expr } };
        }

        // Plain boolean guard
        return .{ .ExprGuard = expr_or_pat };
    }

    fn parseWhereClause(self: *Parser) ParseError!?[]const ast_mod.Decl {
        if (try self.match(.kw_where) == null) return null;

        _ = try self.expectOpenBrace();
        var decls: std.ArrayListUnmanaged(ast_mod.Decl) = .empty;

        while (true) {
            if (try self.checkCloseBrace()) break;
            if (try self.atEnd()) break;

            const decl = self.parseTopDecl() catch |err| switch (err) {
                error.UnexpectedToken, error.InvalidSyntax => {
                    try self.synchronize();
                    while (try self.matchSemi()) {}
                    continue;
                },
                else => return err,
            };
            if (decl) |d| {
                try decls.append(self.allocator, d);
            }
            while (try self.matchSemi()) {}
        }

        _ = try self.expectCloseBrace();
        return try decls.toOwnedSlice(self.allocator);
    }

    // ── Data declarations ──────────────────────────────────────────────

    /// Check if we have an infix type constructor following: `tyvar (varsym|consym) tyvar`
    /// E.g., `data a :+: b = ...` where `:+:` is the infix type constructor.
    fn isInfixTypeConstructor(self: *Parser) ParseError!bool {
        if (!try self.check(.varid)) return false;

        // Check if followed by an operator token
        const tok1 = try self.peekAt(1);
        const tag1 = std.meta.activeTag(tok1.token);
        if (!Parser.isOpTag(tag1)) return false;

        // Check if followed by another varid
        const tok2 = try self.peekAt(2);
        return std.meta.activeTag(tok2.token) == .varid;
    }

    /// Parse an infix type constructor head: e.g., `a :+: b` returns `:+:` and `[a, b]`
    fn parseInfixTypeHead(self: *Parser) ParseError!struct { name: []const u8, tyvars: []const []const u8, span: SourceSpan } {
        const first_tok = try self.expect(.varid);
        const first_tyvar = first_tok.token.varid;

        // Expect varsym or consym (the constructor name)
        const con_tok = try self.advance();
        const con_name: []const u8 = Parser.getOpName(con_tok.token); // Checked by isInfixTypeConstructor

        // Expect the second type variable
        const second_tok = try self.expect(.varid);
        const second_tyvar = second_tok.token.varid;

        // Allocate slice of type variables
        const tyvars = try self.allocator.alloc([]const u8, 2);
        tyvars[0] = first_tyvar;
        tyvars[1] = second_tyvar;

        return .{
            .name = con_name,
            .tyvars = tyvars,
            .span = first_tok.span.merge(second_tok.span),
        };
    }

    fn parseDataDecl(self: *Parser) ParseError!?ast_mod.Decl {
        const start = (try self.expect(.kw_data)).span;

        // Check for infix type constructor: `data a :+: b = ...`
        const infix_head = if (try self.isInfixTypeConstructor()) try self.parseInfixTypeHead() else null;

        const name_tok = if (infix_head != null) null else try self.expect(.conid);

        // Type variables
        var tyvars: std.ArrayListUnmanaged([]const u8) = .empty;

        // For infix head, we already have the type variables
        if (infix_head) |h| {
            try tyvars.appendSlice(self.allocator, h.tyvars);
        } else {
            // Standard form: T a b c  or  T a (n :: Nat)
            while (true) {
                if (try self.check(.varid)) {
                    const tv = try self.advance();
                    try tyvars.append(self.allocator, tv.token.varid);
                } else if (try self.check(.open_paren)) {
                    // Kind-annotated type variable: (n :: Kind)
                    // Parse the variable name and skip the kind annotation.
                    _ = try self.advance(); // consume '('
                    const tv = try self.expect(.varid);
                    _ = try self.expect(.dcolon);
                    // Skip the kind type (balanced parens until matching ')')
                    var depth: u32 = 1;
                    while (depth > 0) {
                        const tok = try self.advance();
                        switch (std.meta.activeTag(tok.token)) {
                            .open_paren => depth += 1,
                            .close_paren => depth -= 1,
                            .eof => {
                                try self.emitErrorMsg(tok.span, "unexpected end of input in kind annotation");
                                return error.UnexpectedToken;
                            },
                            else => {},
                        }
                    }
                    try tyvars.append(self.allocator, tv.token.varid);
                } else break;
            }
        }

        // Check for GADT-style declaration: data T a where { ... }
        // GADT constructors have the form: Con :: Type
        const is_gadt = try self.check(.kw_where);

        var constructors: std.ArrayListUnmanaged(ast_mod.ConDecl) = .empty;
        if (try self.match(.equals) != null) {
            // Standard Haskell 98 style: data T a = Con1 ... | Con2 ...
            const first = try self.parseConDecl();
            try constructors.append(self.allocator, first);
            while (try self.match(.pipe) != null) {
                const con = try self.parseConDecl();
                try constructors.append(self.allocator, con);
            }
        } else if (is_gadt) {
            // GADT style: data T a where { Con1 :: Type1 ; Con2 :: Type2 }
            _ = try self.advance(); // consume `where`
            _ = try self.expectOpenBrace();
            while (true) {
                if (try self.checkCloseBrace()) break;
                if (try self.atEnd()) break;

                const con = try self.parseGADTConDecl();
                try constructors.append(self.allocator, con);

                while (try self.matchSemi()) {}
            }
            _ = try self.expectCloseBrace();
        }

        // Deriving
        const deriving = try self.parseDerivingClause();

        return .{ .Data = .{
            .name = if (infix_head) |h| h.name else name_tok.?.token.conid,
            .tyvars = try tyvars.toOwnedSlice(self.allocator),
            .constructors = try constructors.toOwnedSlice(self.allocator),
            .deriving = deriving,
            .span = self.spanFrom(start),
        } };
    }

    /// Parse a GADT constructor declaration: Con :: Type
    fn parseGADTConDecl(self: *Parser) ParseError!ast_mod.ConDecl {
        const start = try self.currentSpan();
        const name_tok = try self.expect(.conid);

        // Parse the type annotation :: Type
        _ = try self.expect(.dcolon);
        const gadt_type = try self.parseType();

        return ast_mod.ConDecl{
            .name = name_tok.token.conid,
            .fields = &.{}, // GADT constructors don't use fields
            .span = self.spanFrom(start),
            .gadt_type = gadt_type,
        };
    }

    /// Parse standard (H98) constructor declaration, including existentials:
    ///   Con t1 t2 ...
    ///   Con { f1 :: T1, f2 :: T2 }
    ///   forall a. Show a => Con a
    fn parseConDecl(self: *Parser) ParseError!ast_mod.ConDecl {
        const start = try self.currentSpan();

        // Optional existential quantifier: forall a b.
        var ex_tyvars: std.ArrayListUnmanaged([]const u8) = .empty;
        var ex_context: ?ast_mod.Context = null;

        if (try self.check(.kw_forall)) {
            _ = try self.advance(); // consume 'forall'
            while (try self.check(.varid)) {
                const tv = try self.advance();
                try ex_tyvars.append(self.allocator, tv.token.varid);
            }
            // Expect dot
            _ = self.expect(.dot) catch |err| {
                if (err == error.UnexpectedToken) {
                    try self.emitErrorMsg(self.last_span, "expected '.' after type variables in existential quantification");
                }
                return err;
            };
            // Optional context after forall: Show a =>
            if (try self.parseContextOptional()) |ctx| {
                ex_context = ctx;
            } else if (try self.check(.conid) and try self.lookaheadForSingleContextConstraint()) {
                ex_context = .{
                    .constraints = try self.parseSingleContextConstraints(),
                };
            }
        }

        const name_tok = try self.expect(.conid);

        var fields: std.ArrayListUnmanaged(ast_mod.FieldDecl) = .empty;

        // Check for record syntax: Con { field :: Type, ... }
        if (try self.match(.open_brace)) |_| {
            while (true) {
                if (try self.match(.close_brace)) |_| break;

                // Parse field name (varid)
                const field_tok = try self.expect(.varid);
                const field_name = field_tok.token.varid;

                // Parse :: Type
                _ = try self.expect(.dcolon);
                const field_type = try self.parseType();

                try fields.append(self.allocator, .{
                    .Record = .{ .name = field_name, .type = field_type },
                });

                // Check for comma separator
                if (try self.match(.comma) == null) {
                    if (!try self.check(.close_brace)) {
                        try self.emitErrorMsg(field_tok.span, "expected ',' or '}' in record declaration");
                        return error.UnexpectedToken;
                    }
                }
            }
        } else {
            // Regular constructor: Con t1 t2 ...
            // Parse fields as atomic types (constructor arguments)
            // Support strict field annotations: !Type
            while (true) {
                var strict = false;
                if (try self.check(.bang)) {
                    _ = try self.advance(); // consume "!"
                    strict = true;
                }
                const ty = try self.tryParseAtomicType() orelse {
                    if (strict) {
                        // Expected a type after !
                        try self.emitErrorMsg(self.last_span, "expected type after !");
                        return error.UnexpectedToken;
                    }
                    break;
                };
                // TODO: Store strictness in FieldDecl when needed for codegen
                try fields.append(self.allocator, .{ .Plain = ty });
            }
        }

        return ast_mod.ConDecl{
            .name = name_tok.token.conid,
            .fields = try fields.toOwnedSlice(self.allocator),
            .ex_tyvars = try ex_tyvars.toOwnedSlice(self.allocator),
            .ex_context = ex_context,
            .span = self.spanFrom(start),
        };
    }

    fn parseDerivingClause(self: *Parser) ParseError![]const []const u8 {
        if (try self.match(.kw_deriving) == null) return &.{};

        if (try self.check(.open_paren)) {
            _ = try self.advance();
            var classes: std.ArrayListUnmanaged([]const u8) = .empty;
            while (true) {
                if (try self.check(.close_paren)) break;
                const cls = try self.expect(.conid);
                try classes.append(self.allocator, cls.token.conid);
                if (try self.match(.comma) == null) break;
            }
            _ = try self.expect(.close_paren);
            return classes.toOwnedSlice(self.allocator);
        }

        // Single class: deriving Show
        const cls = try self.expect(.conid);
        return self.allocSlice([]const u8, &.{cls.token.conid});
    }

    // ── Newtype declarations ───────────────────────────────────────────

    /// Check if at start of type: can be used for newtype head parsing
    fn isInfixTypeStart(self: *Parser) ParseError!bool {
        // Either a conid (standard form) or varid followed by varsym/consym (infix form)
        const tag = try self.peekTag();
        if (tag == .conid) return false; // Standard form - handled by current code

        // Check for infix form: varid followed by varsym/consym followed by varid
        return try self.isInfixTypeConstructor();
    }

    fn parseNewtypeDecl(self: *Parser) ParseError!?ast_mod.Decl {
        const start = (try self.expect(.kw_newtype)).span;

        // Check for infix type constructor: `newtype a :-> b = ...`
        const infix_head = if (try self.isInfixTypeStart()) try self.parseInfixTypeHead() else null;

        const name_tok = if (infix_head != null) null else try self.expect(.conid);

        var tyvars: std.ArrayListUnmanaged([]const u8) = .empty;

        // For infix head, we already have the type variables
        if (infix_head) |h| {
            try tyvars.appendSlice(self.allocator, h.tyvars);
        } else {
            // Standard form: T a b c
            while (try self.check(.varid)) {
                const tv = try self.advance();
                try tyvars.append(self.allocator, tv.token.varid);
            }
        }

        _ = try self.expect(.equals);
        const constructor = try self.parseConDecl();
        if (constructor.fields.len != 1) {
            try self.emitErrorMsg(constructor.span, "A newtype constructor must have exactly one field");
            return error.UnexpectedToken;
        }

        const deriving = try self.parseDerivingClause();

        return .{ .Newtype = .{
            .name = if (infix_head) |h| h.name else name_tok.?.token.conid,
            .tyvars = try tyvars.toOwnedSlice(self.allocator),
            .constructor = constructor,
            .deriving = deriving,
            .span = self.spanFrom(start),
        } };
    }

    // ── Type alias ─────────────────────────────────────────────────────

    fn parseTypeAliasDecl(self: *Parser) ParseError!?ast_mod.Decl {
        const start = (try self.expect(.kw_type)).span;

        // Check for infix type constructor: `type a ~> b = ...`
        const infix_head = if (try self.isInfixTypeStart()) try self.parseInfixTypeHead() else null;

        const name_tok = if (infix_head != null) null else try self.expect(.conid);

        var tyvars: std.ArrayListUnmanaged([]const u8) = .empty;

        // For infix head, we already have the type variables
        if (infix_head) |h| {
            try tyvars.appendSlice(self.allocator, h.tyvars);
        } else {
            // Standard form: T a b c
            while (try self.check(.varid)) {
                const tv = try self.advance();
                try tyvars.append(self.allocator, tv.token.varid);
            }
        }

        _ = try self.expect(.equals);
        const ty = try self.parseType();

        return .{ .Type = .{
            .name = if (infix_head) |h| h.name else name_tok.?.token.conid,
            .tyvars = try tyvars.toOwnedSlice(self.allocator),
            .type = ty,
            .span = self.spanFrom(start),
        } };
    }

    // ── Class declaration ──────────────────────────────────────────────

    fn parseClassDecl(self: *Parser) ParseError!?ast_mod.Decl {
        const start = (try self.expect(.kw_class)).span;

        // Parse optional superclass context: (Super a) => ...
        const context = try self.parseContextOptional();

        // Parse class name
        const name_tok = try self.expect(.conid);

        // Parse type variables
        var tyvars: std.ArrayListUnmanaged([]const u8) = .empty;
        while (try self.check(.varid)) {
            const tv = try self.advance();
            try tyvars.append(self.allocator, tv.token.varid);
        }

        // Parse functional dependencies (GHC extension): | var+ -> var+ (, var+ -> var+)*
        var fundeps: std.ArrayListUnmanaged(ast_mod.FunDep) = .empty;
        if (try self.match(.pipe) != null) {
            while (true) {
                // Parse determiners (LHS): var+
                var determiners: std.ArrayListUnmanaged([]const u8) = .empty;
                while (try self.check(.varid)) {
                    const tv = try self.advance();
                    try determiners.append(self.allocator, tv.token.varid);
                }
                if (determiners.items.len == 0) {
                    const got = try self.peek();
                    try self.emitErrorMsg(got.span, "expected type variable in functional dependency");
                    return error.UnexpectedToken;
                }

                // Parse arrow
                _ = try self.expect(.arrow_right);

                // Parse determined (RHS): var+
                var determined: std.ArrayListUnmanaged([]const u8) = .empty;
                while (try self.check(.varid)) {
                    const tv = try self.advance();
                    try determined.append(self.allocator, tv.token.varid);
                }
                if (determined.items.len == 0) {
                    const got = try self.peek();
                    try self.emitErrorMsg(got.span, "expected type variable in functional dependency");
                    return error.UnexpectedToken;
                }

                try fundeps.append(self.allocator, .{
                    .determiners = try determiners.toOwnedSlice(self.allocator),
                    .determined = try determined.toOwnedSlice(self.allocator),
                });

                // Check for more fundeps separated by comma
                if (try self.match(.comma) == null) break;
            }
        }

        // Parse class body: type signatures and optional default implementations.
        //
        // A class body may contain two kinds of items (Haskell 2010 §4.3.1):
        //   1. Type signatures:  `name :: Type`
        //   2. Default equations: `name pat… = expr` (on a separate layout line)
        //
        // We collect type signatures and default equations independently,
        // then merge them by method name into ClassMethod nodes.
        //
        // Maps are keyed by name ([]const u8) into their respective lists.
        // We use parallel slices rather than a hash map to avoid dependency on
        // external map libraries while keeping the code simple.
        const MethodTypeSig = struct { name: []const u8, type: ast_mod.Type };
        const MethodDefault = struct { name: []const u8, impl: ast_mod.Match };

        var type_sigs: std.ArrayListUnmanaged(MethodTypeSig) = .empty;
        var defaults: std.ArrayListUnmanaged(MethodDefault) = .empty;

        if (try self.match(.kw_where) != null) {
            _ = try self.expectOpenBrace();
            while (true) {
                if (try self.checkCloseBrace()) break;
                if (try self.atEnd()) break;

                // Determine the method name and whether this item is a type
                // signature or a default equation.
                //
                // Type sig:   `name :: Type`  or  `(op) :: Type`
                // Default eq: `name pats… = rhs`  (name followed by non-`::`).

                // Handle parenthesized operator name: (==) :: …
                const item_name: []const u8 = if (try self.check(.open_paren)) blk: {
                    const tok1 = try self.peekAt(1);
                    if (Parser.isOpTag(std.meta.activeTag(tok1.token))) {
                        const tok2 = try self.peekAt(2);
                        if (std.meta.activeTag(tok2.token) == .close_paren) {
                            _ = try self.advance(); // (
                            const op_tok = try self.advance(); // operator symbol
                            _ = try self.advance(); // )
                            break :blk Parser.getOpName(op_tok.token);
                        }
                    }
                    // Not an operator — unexpected open paren in class body.
                    const got = try self.peek();
                    try self.emitErrorMsg(got.span, "expected method name in class declaration");
                    return error.UnexpectedToken;
                } else if (try self.check(.varid)) blk: {
                    break :blk (try self.advance()).token.varid;
                } else {
                    const got = try self.peek();
                    try self.emitErrorMsg(got.span, "expected method name in class declaration");
                    return error.UnexpectedToken;
                };

                if (try self.check(.dcolon)) {
                    // Type signature: name :: Type
                    _ = try self.advance(); // consume ::
                    const ty = try self.parseType();
                    try type_sigs.append(self.allocator, .{ .name = item_name, .type = ty });
                } else {
                    // Default equation: name pats… = rhs [where …]
                    var pats: std.ArrayListUnmanaged(ast_mod.Pattern) = .empty;
                    while (try self.tryParseArgPattern()) |pat| {
                        try pats.append(self.allocator, pat);
                    }
                    const rhs = try self.parseRhs();
                    const where_clause = try self.parseWhereClause();
                    const impl = ast_mod.Match{
                        .patterns = try pats.toOwnedSlice(self.allocator),
                        .rhs = rhs,
                        .where_clause = where_clause,
                        .span = self.spanFrom(start),
                    };
                    try defaults.append(self.allocator, .{ .name = item_name, .impl = impl });
                }

                while (try self.matchSemi()) {}
            }
            _ = try self.expectCloseBrace();
        }

        // Merge type signatures and default equations into ClassMethod nodes.
        // Every type signature becomes a method; default equations without a
        // corresponding type signature are silently dropped (ill-formed class).
        // Multiple default equations for the same method are collected into a slice.
        var methods: std.ArrayListUnmanaged(ast_mod.ClassMethod) = .empty;
        for (type_sigs.items) |sig| {
            // Collect all matching default equations by name.
            var impls: std.ArrayListUnmanaged(ast_mod.Match) = .empty;
            for (defaults.items) |def| {
                if (std.mem.eql(u8, def.name, sig.name)) {
                    try impls.append(self.allocator, def.impl);
                }
            }
            try methods.append(self.allocator, .{
                .name = sig.name,
                .type = sig.type,
                .default_implementation = if (impls.items.len > 0)
                    try impls.toOwnedSlice(self.allocator)
                else
                    null,
            });
        }

        return .{ .Class = .{
            .context = context,
            .class_name = name_tok.token.conid,
            .tyvars = try tyvars.toOwnedSlice(self.allocator),
            .fundeps = try fundeps.toOwnedSlice(self.allocator),
            .methods = try methods.toOwnedSlice(self.allocator),
            .span = self.spanFrom(start),
        } };
    }

    // ── Instance declaration ───────────────────────────────────────────

    fn parseInstanceDecl(self: *Parser) ParseError!?ast_mod.Decl {
        const start = (try self.expect(.kw_instance)).span;

        // Optional overlap pragma between `instance` and the head, e.g.
        // `instance {-# OVERLAPPING #-} Show [Bool] where …`.
        const overlap = (try self.tryParseOverlapPragma()) orelse .none;

        // Parse optional context from the instance head
        const context = try self.parseContextOptional();

        // Parse the instance type (e.g., Eq Bool or Monad (Maybe a))
        const ty = try self.parseType();

        var bindings: std.ArrayListUnmanaged(ast_mod.FunBinding) = .empty;
        if (try self.match(.kw_where) != null) {
            _ = try self.expectOpenBrace();

            // Collect raw decls so we can merge multi-equation method bindings
            // before handing them to the desugarer.  Without this step a method
            // like `show Nothing = …; show (Just x) = …` would be parsed as two
            // *separate* FunBindings; the desugarer only ever picks up the first
            // one, producing non-exhaustive patterns at runtime.
            var raw_decls: std.ArrayListUnmanaged(ast_mod.Decl) = .empty;
            defer raw_decls.deinit(self.allocator);

            while (true) {
                if (try self.checkCloseBrace()) break;
                if (try self.atEnd()) break;

                const decl = self.parseTopDecl() catch |err| switch (err) {
                    error.UnexpectedToken, error.InvalidSyntax => {
                        try self.synchronize();
                        while (try self.matchSemi()) {}
                        continue;
                    },
                    else => return err,
                };
                if (decl) |d| {
                    if (d == .FunBind) try raw_decls.append(self.allocator, d);
                }
                while (try self.matchSemi()) {}
            }
            _ = try self.expectCloseBrace();

            // Merge equations that belong to the same method name, mirroring
            // the top-level `mergeFunBinds` call in `parseModule`.
            const merged = try self.mergeFunBinds(try raw_decls.toOwnedSlice(self.allocator));
            defer self.allocator.free(merged);
            for (merged) |d| {
                if (d == .FunBind) try bindings.append(self.allocator, d.FunBind);
            }
        }

        return .{ .Instance = .{
            .context = context,
            .constructor_type = ty,
            .bindings = try bindings.toOwnedSlice(self.allocator),
            .overlap = overlap,
            .span = self.spanFrom(start),
        } };
    }

    // ── Default declaration ────────────────────────────────────────────

    // ── Foreign declarations ───────────────────────────────────────────

    /// Parse a foreign declaration (Haskell 2010 §8.4, extended with `prim`).
    ///
    /// Grammar:
    ///   foreign import <calling_convention> "<foreign_name>" <binding_name> :: <type>
    ///
    /// Where:
    ///   <calling_convention> = varid (e.g., "prim", "ccall")
    ///   <foreign_name>       = string literal
    ///   <binding_name>       = varid
    fn parseForeignDecl(self: *Parser) ParseError!?ast_mod.Decl {
        const start = (try self.expect(.kw_foreign)).span;

        // Expect `import` keyword.
        _ = try self.expect(.kw_import);

        // Calling convention is a regular identifier (e.g., prim, ccall).
        const conv_tok = try self.expect(.varid);
        const calling_convention = conv_tok.token.varid;

        // The foreign entity name is a string literal (e.g., "add_Int").
        const name_tok = try self.expect(.lit_string);
        const foreign_name = name_tok.token.lit_string;

        // The Haskell binding name (e.g., primAddInt).
        const binding_tok = try self.expect(.varid);
        const binding_name = binding_tok.token.varid;

        // Expect `::` and parse the type signature.
        _ = try self.expect(.dcolon);
        const ty = try self.parseType();

        return .{ .Foreign = .{
            .calling_convention = calling_convention,
            .foreign_name = foreign_name,
            .binding_name = binding_name,
            .type = ty,
            .span = self.spanFrom(start),
        } };
    }

    fn parseDefaultDecl(self: *Parser) ParseError!?ast_mod.Decl {
        const start = (try self.expect(.kw_default)).span;
        _ = try self.expect(.open_paren);
        var types: std.ArrayListUnmanaged(ast_mod.Type) = .empty;
        while (true) {
            if (try self.check(.close_paren)) break;
            const ty = try self.parseType();
            try types.append(self.allocator, ty);
            if (try self.match(.comma) == null) break;
        }
        _ = try self.expect(.close_paren);

        return .{ .Default = .{
            .types = try types.toOwnedSlice(self.allocator),
            .span = self.spanFrom(start),
        } };
    }

    // ── Fixity declarations ────────────────────────────────────────────

    fn parseFixityDecl(self: *Parser) ParseError!?ast_mod.Decl {
        const start = try self.currentSpan();
        const fixity_tok = try self.advance();
        const fixity: ast_mod.Fixity = switch (std.meta.activeTag(fixity_tok.token)) {
            .kw_infixl => .InfixL,
            .kw_infixr => .InfixR,
            .kw_infix => .InfixN,
            else => unreachable,
        };

        // Parse precedence (optional, defaults to 9)
        var prec: u8 = 9;
        if (try self.check(.lit_integer)) {
            const prec_tok = try self.advance();
            prec = @intCast(@min(9, @max(0, prec_tok.token.lit_integer)));
        }

        // Parse operator names and register them in the fixity environment.
        // Names may be symbol operators (varsym/consym) or backtick-quoted
        // identifiers (varid/conid inside backticks).
        while (true) {
            const tag = try self.peekTag();
            const op_name: []const u8 = if (Parser.isOpTag(tag))
                Parser.getOpName((try self.advance()).token)
            else if (tag == .varid)
                (try self.advance()).token.varid
            else if (tag == .backtick) blk: {
                // `name` — backtick-wrapped identifier in fixity declaration
                _ = try self.advance(); // opening backtick
                const id_tok = try self.peek();
                const id_name: []const u8 = switch (std.meta.activeTag(id_tok.token)) {
                    .varid => blk2: {
                        _ = try self.advance();
                        break :blk2 id_tok.token.varid;
                    },
                    .conid => blk2: {
                        _ = try self.advance();
                        break :blk2 id_tok.token.conid;
                    },
                    else => {
                        try self.emitErrorMsg(id_tok.span, "expected identifier in backtick fixity declaration");
                        return error.UnexpectedToken;
                    },
                };
                _ = try self.expect(.backtick); // closing backtick
                break :blk id_name;
            } else break;

            try self.registerFixity(op_name, fixity, prec);

            if (try self.match(.comma) == null) break;
        }

        // Fixity declarations are parser metadata; they don't produce AST nodes.
        // TODO: Add FixityDecl to Decl union when needed for pretty-printing.
        _ = start;
        return null;
    }

    // ── Type parsing ───────────────────────────────────────────────────
    // (Issue #32: Type expressions)

    /// Parse a complete type, including optional forall quantification
    /// and type class constraints.
    ///
    /// Grammar:
    ///   type        -> forall . type | context=> type | ty
    ///   forall      -> forall tyvars . type
    ///   context     -> ( constraints ) => | constraint =>
    ///   constraints -> constraint , constraints | constraint
    ///   constraint  -> qtycon tyvar_1 ... tyvar_n | ( type )
    ///   ty          -> tyapps (-> ty)*
    ///   tyapps      -> tyapp tyapp*
    ///   tyapp       -> atype
    ///   atype       -> gtycon | tyvar | ( ty ) | ( tys ) | [ ty ]
    ///   tys         -> ty , tys | ty
    ///
    /// Precedence:
    ///   forall:   outermost, binds over context
    ///   context:  binds over -> and type application
    ///   function: right-associative, lowest precedence in type expressions
    ///   app:      left-associative
    fn parseType(self: *Parser) ParseError!ast_mod.Type {
        // forall quantification: forall a b. Type
        if (try self.check(.kw_forall)) {
            return try self.parseForall();
        }

        // context: (Eq a, Show a) => Type OR Eq a => Type
        // Check for parenthesized context first
        if (try self.parseContextOptional()) |ctx| {
            // Consumed the context and =>, now parse the type
            const ty = try self.parseTy();
            return .{
                .Forall = .{
                    .tyvars = &.{},
                    .context = ctx,
                    .type = try self.allocNode(ast_mod.Type, ty),
                },
            };
        }

        // Check for single constraint without parentheses: Eq a => Type
        if (try self.check(.conid)) {
            // This might be a context: ConId => Type
            // Use lookahead to see if after the conid and types we see =>
            if (try self.lookaheadForSingleContextConstraint()) {
                return try self.parseSingleContextType();
            }
        }

        return try self.parseTy();
    }

    /// Look ahead to check if we have a single constraint context: ConId ... =>
    fn lookaheadForSingleContextConstraint(self: *Parser) ParseError!bool {
        // Current token is conid (already checked by caller)
        // Peek ahead: conid + types + =>
        var offset: u32 = 1;

        // Skip past type applications (conid, varid, or parenthesized types)
        while (true) {
            const tok = try self.peekAt(offset);
            offset += 1;
            switch (std.meta.activeTag(tok.token)) {
                .varid => {}, // type variable, continue
                .conid => {}, // type constructor, continue
                .open_paren => {
                    // Skip over parenthesized type
                    var depth: u32 = 1;
                    while (depth > 0) {
                        const p = try self.peekAt(offset);
                        offset += 1;
                        switch (std.meta.activeTag(p.token)) {
                            .open_paren => depth += 1,
                            .close_paren => depth -= 1,
                            .eof => return false,
                            else => {},
                        }
                    }
                },
                .open_bracket => {
                    // Skip over list type
                    var depth: u32 = 1;
                    while (depth > 0) {
                        const b = try self.peekAt(offset);
                        offset += 1;
                        switch (std.meta.activeTag(b.token)) {
                            .open_bracket => depth += 1,
                            .close_bracket => depth -= 1,
                            .eof => return false,
                            else => {},
                        }
                    }
                },
                .darrow => return true, // Found =>, this is a context!
                else => return false, // Found something else, not a context
            }
        }
    }

    /// Parse a type with a single (non-parenthesized) constraint: Eq a => Type
    fn parseSingleContextType(self: *Parser) ParseError!ast_mod.Type {
        // Parse the single constraint
        const class_tok = try self.expect(.conid);

        // Parse the type applications for this constraint
        var types: std.ArrayListUnmanaged(ast_mod.Type) = .empty;
        while (try self.isTypeStart()) {
            const ty = try self.parseTypeApp();
            try types.append(self.allocator, ty);
        }

        // Expect =>
        _ = try self.expect(.darrow);

        // Parse the actual type
        const ty = try self.parseTy();

        return .{
            .Forall = .{
                .tyvars = &.{},
                .context = .{
                    .constraints = try self.allocSlice(ast_mod.Assertion, &.{
                        .{
                            .class_name = class_tok.token.conid,
                            .types = try types.toOwnedSlice(self.allocator),
                        },
                    }),
                },
                .type = try self.allocNode(ast_mod.Type, ty),
            },
        };
    }

    /// Parse forall quantification: `forall a b c. Type`
    fn parseForall(self: *Parser) ParseError!ast_mod.Type {
        _ = try self.expect(.kw_forall);

        // Parse type variables
        var tyvars: std.ArrayListUnmanaged([]const u8) = .empty;
        while (try self.check(.varid)) {
            const tv = try self.advance();
            try tyvars.append(self.allocator, tv.token.varid);
        }

        // Expect dot
        _ = self.expect(.dot) catch |err| {
            if (err == error.UnexpectedToken) {
                try self.emitErrorMsg(self.last_span, "expected '.' after type variables in forall quantification");
            }
            return err;
        };

        // Parse optional context (can be parenthesized or single)
        var context: ?ast_mod.Context = null;
        if (try self.parseContextOptional()) |ctx| {
            context = ctx;
        } else if (try self.check(.conid) and try self.lookaheadForSingleContextConstraint()) {
            context = .{
                .constraints = try self.parseSingleContextConstraints(),
            };
        }

        // Parse the type
        const ty = try self.parseTy();

        return .{
            .Forall = .{
                .tyvars = try tyvars.toOwnedSlice(self.allocator),
                .context = context,
                .type = try self.allocNode(ast_mod.Type, ty),
            },
        };
    }

    /// Parse single context constraints (without parentheses but WITH =>) for use in forall
    /// Returns just the constraints slice
    fn parseSingleContextConstraints(self: *Parser) ParseError![]const ast_mod.Assertion {
        var constraints: std.ArrayListUnmanaged(ast_mod.Assertion) = .empty;

        const class_tok = try self.expect(.conid);

        // Parse the type applications for this constraint
        var types: std.ArrayListUnmanaged(ast_mod.Type) = .empty;
        while (try self.isTypeStart()) {
            const ty = try self.parseTypeApp();
            try types.append(self.allocator, ty);
        }

        try constraints.append(self.allocator, .{
            .class_name = class_tok.token.conid,
            .types = try types.toOwnedSlice(self.allocator),
        });

        // Consume the =>
        _ = try self.expect(.darrow);

        return try constraints.toOwnedSlice(self.allocator);
    }

    /// Parse an optional context prefix, handling two forms (Haskell 2010 §4.1.3):
    ///
    ///   Parenthesized: `(Eq a, Show b) =>`  — one or more constraints in parens
    ///   Bare single:   `Eq a =>`            — exactly one constraint, no parens
    ///
    /// Returns null if no context is present. Uses lookahead to distinguish a
    /// context from the declaration head that follows it (e.g. the class name).
    fn parseContextOptional(self: *Parser) ParseError!?ast_mod.Context {
        const tag = try self.peekTag();

        // ── Parenthesized context: ( constraints ) => ──────────────────────
        if (tag == .open_paren) {
            // Token 1 must be conid (class name) for a context.
            const tok1 = try self.peekAt(1);
            if (std.meta.activeTag(tok1.token) != .conid) return null;

            // Scan forward through balanced parens to find ) followed by =>.
            var depth: u32 = 1;
            var offset: u32 = 1;
            while (depth > 0) {
                offset += 1;
                const tok = try self.peekAt(offset);
                switch (std.meta.activeTag(tok.token)) {
                    .open_paren => depth += 1,
                    .close_paren => depth -= 1,
                    .eof => return null,
                    else => {},
                }
            }
            offset += 1;
            const after_paren = try self.peekAt(offset);
            if (std.meta.activeTag(after_paren.token) != .darrow) return null;

            // Confirmed parenthesized context — consume it.
            _ = try self.advance(); // (
            const constraints = try self.parseConstraints();
            _ = try self.expect(.close_paren);
            _ = try self.expect(.darrow);
            return ast_mod.Context{ .constraints = constraints };
        }

        // ── Bare single-constraint context: ClassName tyvar … => ───────────
        // Only attempted when the caller is in a declaration-head position
        // (class/instance head), where darrow cannot appear in the head itself.
        // The lookahead is identical to lookaheadForSingleContextConstraint but
        // restricted to tokens that could only appear in a type constraint
        // (no arrow, no equals, no where, no braces).
        if (tag == .conid) {
            if (try self.lookaheadBareContext()) {
                const constraint = try self.parseConstraint();
                _ = try self.expect(.darrow);
                const constraints = try self.allocSlice(ast_mod.Assertion, &.{constraint});
                return ast_mod.Context{ .constraints = constraints };
            }
        }

        return null;
    }

    /// Lookahead check: is the current conid token the start of a bare
    /// single-constraint context followed by `=>`?
    ///
    /// Scans forward skipping conids, varids, and balanced parens/brackets.
    /// Returns true only if `=>` is found before any token that can only
    /// appear in a declaration head (arrow `->`, `=`, `where`, braces, EOF).
    ///
    /// This is deliberately conservative: it returns false if it sees `->`,
    /// which cannot appear inside a constraint but CAN appear in a type after
    /// the constraint. This prevents misidentifying `Eq a -> b` as a context.
    fn lookaheadBareContext(self: *Parser) ParseError!bool {
        var offset: u32 = 1; // start past the already-peeked conid
        while (true) {
            const tok = try self.peekAt(offset);
            switch (std.meta.activeTag(tok.token)) {
                .darrow => return true,
                // Tokens that terminate the bare constraint scan without darrow.
                //
                // An *unbalanced* closer means the scan has walked out of the
                // syntactic unit a constraint could occupy.  Balanced groups
                // never reach here; they are skipped wholesale below.  Without
                // the two closers the scan escapes its enclosing parentheses
                // and can reach a `=>` belonging to an outer context, so the
                // inner `(Maybe a)` of `instance Foo (Maybe a) => …` is itself
                // mistaken for a context (#923).
                .close_paren,
                .close_bracket,
                .arrow_right,
                .equals,
                .kw_where,
                .open_brace,
                .v_open_brace,
                .close_brace,
                .v_close_brace,
                .semi,
                .v_semi,
                .eof,
                => return false,
                .open_paren => {
                    // Skip balanced parens (e.g. Monad (m a) =>).
                    offset += 1;
                    var depth: u32 = 1;
                    while (depth > 0) {
                        const inner = try self.peekAt(offset);
                        offset += 1;
                        switch (std.meta.activeTag(inner.token)) {
                            .open_paren => depth += 1,
                            .close_paren => depth -= 1,
                            .eof => return false,
                            else => {},
                        }
                    }
                    // `offset` already sits past the matching `)`; skipping the
                    // shared advance below is what keeps this scan from
                    // swallowing the following token (#923).
                    continue;
                },
                .open_bracket => {
                    // Skip balanced brackets (e.g. Container [] =>).
                    offset += 1;
                    var depth: u32 = 1;
                    while (depth > 0) {
                        const inner = try self.peekAt(offset);
                        offset += 1;
                        switch (std.meta.activeTag(inner.token)) {
                            .open_bracket => depth += 1,
                            .close_bracket => depth -= 1,
                            .eof => return false,
                            else => {},
                        }
                    }
                    // See the `.open_paren` note above.
                    continue;
                },
                else => {}, // varid, conid, etc. — part of constraint
            }
            offset += 1;
        }
    }

    /// Parse context constraints: `Eq a, Show b`, where we already know this is a context
    /// Assumes we've consumed the opening paren and confirmed the first token is conid
    fn parseConstraints(self: *Parser) ParseError![]const ast_mod.Assertion {
        var constraints: std.ArrayListUnmanaged(ast_mod.Assertion) = .empty;

        // Parse first constraint
        const first = try self.parseConstraint();
        try constraints.append(self.allocator, first);

        // Parse additional constraints separated by commas
        while (try self.match(.comma) != null) {
            const constraint = try self.parseConstraint();
            try constraints.append(self.allocator, constraint);
        }

        return try constraints.toOwnedSlice(self.allocator);
    }

    /// Parse a single constraint: `Eq a`, `Show Int`, `Monad m`
    /// assumes the first token is a conid (already checked by caller)
    fn parseConstraint(self: *Parser) ParseError!ast_mod.Assertion {
        // Class name (must be a conid)
        const class_tok = try self.expect(.conid);

        // Parse the type applications: could be a single tyvar or a more complex type
        var types: std.ArrayListUnmanaged(ast_mod.Type) = .empty;

        while (try self.isTypeStart()) {
            const ty = try self.parseTypeApp();
            try types.append(self.allocator, ty);
        }

        // If no types were parsed, we need at least one
        if (types.items.len == 0) {
            try self.emitErrorMsg(class_tok.span, "type constraint requires at least one type argument");
            return error.UnexpectedToken;
        }

        return ast_mod.Assertion{
            .class_name = class_tok.token.conid,
            .types = try types.toOwnedSlice(self.allocator),
        };
    }

    /// Check if current token can start a type
    fn isTypeStart(self: *Parser) ParseError!bool {
        const tag = try self.peekTag();
        return switch (tag) {
            .varid, .conid, .varsym, .consym, .open_paren, .open_bracket => true,
            else => false,
        };
    }

    /// Parse a type without forall or context (the base type expressions)
    fn parseTy(self: *Parser) ParseError!ast_mod.Type {
        const ty = try self.parseTypeApp();

        // Function arrow: a -> b -> c (right-associative)
        if (try self.check(.arrow_right)) {
            return try self.parseFunType(ty);
        }

        return ty;
    }

    /// Parse a function type: `ty -> ty -> ty` (right-associative)
    fn parseFunType(self: *Parser, first_ty: ast_mod.Type) ParseError!ast_mod.Type {
        var parts: std.ArrayListUnmanaged(*const ast_mod.Type) = .empty;
        const first = try self.allocNode(ast_mod.Type, first_ty);
        try parts.append(self.allocator, first);

        while (try self.match(.arrow_right) != null) {
            const next = try self.parseTy();
            try parts.append(self.allocator, try self.allocNode(ast_mod.Type, next));
        }

        return .{ .Fun = try parts.toOwnedSlice(self.allocator) };
    }

    fn parseTypeApp(self: *Parser) ParseError!ast_mod.Type {
        var parts: std.ArrayListUnmanaged(*const ast_mod.Type) = .empty;
        const first = try self.parseAtomicType();
        try parts.append(self.allocator, try self.allocNode(ast_mod.Type, first));

        while (true) {
            const arg = try self.tryParseAtomicType() orelse break;
            try parts.append(self.allocator, try self.allocNode(ast_mod.Type, arg));
        }

        if (parts.items.len == 1) {
            const only = parts.items[0].*;
            self.allocator.destroy(parts.items[0]);
            self.allocator.free(try parts.toOwnedSlice(self.allocator));
            return only;
        }

        return .{ .App = try parts.toOwnedSlice(self.allocator) };
    }

    fn parseAtomicType(self: *Parser) ParseError!ast_mod.Type {
        return try self.tryParseAtomicType() orelse {
            const got = try self.peek();
            try self.emitErrorMsg(got.span, "expected type");
            return error.UnexpectedToken;
        };
    }

    fn tryParseAtomicType(self: *Parser) ParseError!?ast_mod.Type {
        const tag = try self.peekTag();
        switch (tag) {
            .conid => {
                const tok = try self.advance();
                return .{ .Con = .{
                    .name = tok.token.conid,
                    .span = tok.span,
                } };
            },
            .varsym => {
                // Type operator (non-colon-starting): e.g., `->`, `++`
                const tok = try self.advance();
                return .{ .Con = .{
                    .name = tok.token.varsym,
                    .span = tok.span,
                } };
            },
            .consym => {
                // Constructor operator (colon-starting): e.g., `:`, `:+:`
                const tok = try self.advance();
                return .{ .Con = .{
                    .name = tok.token.consym,
                    .span = tok.span,
                } };
            },
            .varid => {
                const tok = try self.advance();
                return .{ .Var = tok.token.varid };
            },
            .open_paren => {
                _ = try self.advance();
                // Unit type ()
                if (try self.check(.close_paren)) {
                    _ = try self.advance();
                    return .{ .Tuple = &.{} };
                }
                // Tuple type or parenthesized type
                const first = try self.parseType();
                if (try self.check(.comma)) {
                    var parts: std.ArrayListUnmanaged(*const ast_mod.Type) = .empty;
                    try parts.append(self.allocator, try self.allocNode(ast_mod.Type, first));
                    while (try self.match(.comma) != null) {
                        const next = try self.parseType();
                        try parts.append(self.allocator, try self.allocNode(ast_mod.Type, next));
                    }
                    _ = try self.expect(.close_paren);
                    return .{ .Tuple = try parts.toOwnedSlice(self.allocator) };
                }
                _ = try self.expect(.close_paren);
                return .{ .Paren = try self.allocNode(ast_mod.Type, first) };
            },
            .open_bracket => {
                const open = try self.advance();
                // `[]` on its own is the list *type constructor* (H2010
                // §4.1.2), not a list of something.  It appears unsaturated
                // in higher-kinded instance heads — `instance Functor []`.
                if (try self.check(.close_bracket)) {
                    _ = try self.advance();
                    return .{ .Con = .{
                        .name = "[]",
                        .span = self.spanFrom(open.span),
                    } };
                }
                const inner = try self.parseType();
                _ = try self.expect(.close_bracket);
                return .{ .List = try self.allocNode(ast_mod.Type, inner) };
            },
            else => return null,
        }
    }

    // ── Expression parsing ───────────────────────────────────────────
    //
    // Grammar hierarchy (Haskell 2010 §3):
    //   exp      → infixexp                  (top level)
    //   infixexp → lexp (qop lexp)*          (infix operators, prec 0–9)
    //   lexp     → fexp                      (lambda/let/case/if/do are issue #30)
    //   fexp     → aexp (aexp)*              (function application, highest prec)
    //   aexp     → var | con | lit | (exp) | [exp,…] | …
    //
    // We use precedence climbing for the infixexp level.

    fn parseExpr(self: *Parser) ParseError!ast_mod.Expr {
        // parseInfixExpr delegates to continueInfixExpr which handles
        // both operator climbing and type annotations (expr :: Type).
        return self.parseInfixExpr(0);
    }

    /// Check if we're looking at a type annotation (::)
    fn isTypeAnnotation(self: *Parser) ParseError!bool {
        const tag = try self.peekTag();
        if (tag == .dcolon) return true;
        if (tag == .consym) {
            const tok = try self.peek();
            return std.mem.eql(u8, tok.token.consym, "::");
        }
        return false;
    }

    /// Parse a type annotation: expr :: Type
    fn parseTypeAnnotation(self: *Parser, left_expr: ast_mod.Expr) ParseError!ast_mod.Expr {
        _ = try self.advance(); // consume ::
        const ty = try self.parseType();
        return .{ .TypeAnn = .{
            .expr = try self.allocNode(ast_mod.Expr, left_expr),
            .type = ty,
        } };
    }

    /// Precedence climbing for infix operators.
    ///
    /// Parses a function-application chain (fexp) as the initial LHS, then
    /// delegates to `continueInfixExpr` for the climbing loop. Handles
    /// varsym, consym, binary minus, and backtick-enclosed identifiers.
    ///
    /// Also handles prefix negation (lexp → - infixexp, Haskell 2010 §3.4).
    /// Prefix `-` has precedence 6 (same as binary `-`).
    ///
    /// Backtick infix: `f`  →  InfixApp with op.name = "f"
    /// (Haskell 2010 §3.4)
    fn parseInfixExpr(self: *Parser, min_prec: u8) ParseError!ast_mod.Expr {
        // Prefix negation: lexp → - infixexp.  Negation has precedence 6.
        // Handled here (lexp level) rather than in tryParseAtomicExpr (aexp level)
        // so that `f - x` correctly parses as infix subtraction, not App(f, Negate(x)).
        if (try self.check(.minus)) {
            _ = try self.advance();
            const inner = try self.parseInfixExpr(7); // right-recursive: prec 6+1
            return .{ .Negate = try self.allocNode(ast_mod.Expr, inner) };
        }
        const lhs = try self.parseAppExpr();
        return self.continueInfixExpr(lhs, min_prec);
    }

    /// Continue precedence climbing from an already-parsed LHS expression.
    ///
    /// This is the infix-climbing loop of `parseInfixExpr` factored out so
    /// that callers (e.g. the parenthesised-expression parser) can provide
    /// an LHS that was parsed by a different means (e.g. `parseAppExpr`) and
    /// still get full operator support including backtick infix.
    ///
    /// Also handles type annotations (`expr :: Type`) which are not strictly
    /// infix operators but appear in expression position.
    fn continueInfixExpr(self: *Parser, initial_lhs: ast_mod.Expr, min_prec: u8) ParseError!ast_mod.Expr {
        var lhs = initial_lhs;

        while (true) {
            const tag = try self.peekTag();

            const is_op = Parser.isOpTag(tag);
            const is_backtick = (tag == .backtick);
            if (!is_op and !is_backtick) break;

            const op_tok: LocatedToken = try self.peek();
            const op_name: []const u8 = if (is_backtick) blk: {
                const id_tok = try self.peekAt(1);
                const id_name: []const u8 = switch (std.meta.activeTag(id_tok.token)) {
                    .varid => id_tok.token.varid,
                    .conid => id_tok.token.conid,
                    else => break,
                };
                const close_tok = try self.peekAt(2);
                if (std.meta.activeTag(close_tok.token) != .backtick) break;
                break :blk id_name;
            } else Parser.getOpName(op_tok.token);

            // For backtick operators, check if this is a left section: (expr `op`)
            // If the token after the closing backtick is `)`, don't consume it here.
            // Let the paren handler construct the LeftSection.
            if (is_backtick) {
                const after_close_bt = try self.peekAt(3);
                if (std.meta.activeTag(after_close_bt.token) == .close_paren) {
                    break;
                }
            }

            const info = self.getFixity(op_name) orelse default_fixity;
            if (info.precedence < min_prec) break;
            if (info.fixity == .InfixN and info.precedence == min_prec and min_prec > 0) break;

            const next_prec: u8 = switch (info.fixity) {
                .InfixL, .InfixN => info.precedence + 1,
                .InfixR => info.precedence,
            };

            const op_span: SourceSpan = if (is_backtick) blk: {
                const bt1 = try self.advance();
                const id = try self.advance();
                const bt2 = try self.advance();
                break :blk bt1.span.merge(bt2.span).merge(id.span);
            } else blk: {
                _ = try self.advance();
                break :blk op_tok.span;
            };

            const rhs = try self.parseInfixExpr(next_prec);

            const lhs_node = try self.allocNode(ast_mod.Expr, lhs);
            const rhs_node = try self.allocNode(ast_mod.Expr, rhs);
            lhs = .{ .InfixApp = .{
                .left = lhs_node,
                .op = .{ .name = op_name, .span = op_span },
                .right = rhs_node,
            } };
        }

        // Type annotation: expr :: Type
        // Binds looser than all infix operators, so we check after the climbing loop.
        if (try self.isTypeAnnotation()) {
            return self.parseTypeAnnotation(lhs);
        }

        return lhs;
    }

    /// Parse a function application chain: `f x y z` → App(App(App(f, x), y), z).
    fn parseAppExpr(self: *Parser) ParseError!ast_mod.Expr {
        var func = try self.parseAtomicExpr();

        while (true) {
            const arg = try self.tryParseAtomicExpr() orelse break;
            const fn_node = try self.allocNode(ast_mod.Expr, func);
            const arg_node = try self.allocNode(ast_mod.Expr, arg);
            func = .{ .App = .{ .fn_expr = fn_node, .arg_expr = arg_node } };
        }

        // Handle type applications: f @Int, read @Double (GHC TypeApplications extension)
        // Multiple type applications can be chained: f @Int @Bool
        while (try self.check(.at)) {
            const at_tok = try self.advance();
            if (!try self.isTypeStart()) {
                try self.emitErrorMsg(at_tok.span, "expected type after @ in type application");
                return error.UnexpectedToken;
            }
            const ty = try self.parseType();
            const func_node = try self.allocNode(ast_mod.Expr, func);
            func = .{ .TypeApp = .{
                .fn_expr = func_node,
                .type = ty,
                .span = at_tok.span,
            } };
        }

        // Check for record update: expr { field = value, ... }
        // This can follow any expression, e.g., `point { x = 10 }` or `f point { x = 10 }`
        if (try self.check(.open_brace)) {
            return try self.parseRecordUpdate(func);
        }

        return func;
    }

    /// Finish a parenthesised tuple expression whose first component has
    /// already been parsed and whose next token is a comma.  Consumes the
    /// remaining components and the closing paren.  A trailing comma is
    /// tolerated, matching the surrounding parser's leniency.
    fn finishTupleExpr(self: *Parser, first: ast_mod.Expr) ParseError!ast_mod.Expr {
        var items: std.ArrayListUnmanaged(ast_mod.Expr) = .empty;
        try items.append(self.allocator, first);
        while (try self.match(.comma) != null) {
            if (try self.check(.close_paren)) break;
            try items.append(self.allocator, try self.parseExpr());
        }
        _ = try self.expect(.close_paren);
        return .{ .Tuple = try items.toOwnedSlice(self.allocator) };
    }

    fn parseAtomicExpr(self: *Parser) ParseError!ast_mod.Expr {
        return try self.tryParseAtomicExpr() orelse {
            const got = try self.peek();
            try self.emitErrorMsg(got.span, "expected expression");
            return error.UnexpectedToken;
        };
    }

    fn tryParseAtomicExpr(self: *Parser) ParseError!?ast_mod.Expr {
        const tag = try self.peekTag();
        switch (tag) {
            .varid => {
                const tok = try self.advance();
                return .{ .Var = .{ .name = tok.token.varid, .span = tok.span } };
            },
            .underscore => {
                const tok = try self.advance();
                return .{ .Var = .{ .name = "_", .span = tok.span } };
            },
            .conid => {
                const tok = try self.advance();
                // Check for record construction: Con { ... }
                if (try self.check(.open_brace)) {
                    return try self.parseRecordCon(tok.token.conid, tok.span);
                }
                return .{ .Var = .{ .name = tok.token.conid, .span = tok.span } };
            },
            .lit_integer => {
                const tok = try self.advance();
                return .{ .Lit = .{ .Int = .{ .value = tok.token.lit_integer, .span = tok.span } } };
            },
            .lit_float => {
                const tok = try self.advance();
                return .{ .Lit = .{ .Float = .{ .value = tok.token.lit_float, .span = tok.span } } };
            },
            .lit_string => {
                const tok = try self.advance();
                return .{ .Lit = .{ .String = .{ .value = tok.token.lit_string, .span = tok.span } } };
            },
            .lit_char => {
                const tok = try self.advance();
                return .{ .Lit = .{ .Char = .{ .value = tok.token.lit_char, .span = tok.span } } };
            },
            .open_paren => {
                _ = try self.advance();
                const next_tag = try self.peekTag();

                // Check for right operator section: (op expr) or (op)
                // Right sections start with a symbol operator or backtick identifier.
                if (next_tag == .varsym or next_tag == .consym or next_tag == .minus) {
                    const op_tok = try self.advance();
                    const op_name: []const u8 = if (next_tag == .minus)
                        "-"
                    else switch (op_tok.token) {
                        .varsym => |s| s,
                        .consym => |c| c,
                        else => unreachable,
                    };

                    // Right section with expression: (op expr)
                    if (try self.check(.close_paren)) {
                        _ = try self.advance();
                        // Just the operator: (+), (-), etc. — operator as expression.
                        return .{ .Var = .{ .name = op_name, .span = op_tok.span } };
                    }

                    const right_expr = try self.parseExpr();
                    _ = try self.expect(.close_paren);

                    // Haskell 2010 §3.5: `(- e)` is NOT a right section — it is
                    // prefix negation, equivalent to `negate e`.  All other
                    // operators in this position form a right section.
                    if (next_tag == .minus) {
                        return .{ .Negate = try self.allocNode(ast_mod.Expr, right_expr) };
                    }

                    return .{ .RightSection = .{
                        .op = .{ .name = op_name, .span = op_tok.span },
                        .expr = try self.allocNode(ast_mod.Expr, right_expr),
                    } };
                }

                // Backtick right section: (`f` expr) or (`f`)
                // (Haskell 2010 §3.5: operator section with backtick function)
                if (next_tag == .backtick) {
                    const bt1 = try self.advance(); // opening backtick
                    const id_tok = try self.peek();
                    const op_name: []const u8 = switch (std.meta.activeTag(id_tok.token)) {
                        .varid => blk: {
                            _ = try self.advance();
                            break :blk id_tok.token.varid;
                        },
                        .conid => blk: {
                            _ = try self.advance();
                            break :blk id_tok.token.conid;
                        },
                        else => {
                            // Not a backtick section — fall through to normal paren parsing.
                            // Put backtick back by... we can't un-advance. Emit error.
                            try self.emitErrorMsg(id_tok.span, "expected identifier after backtick in section");
                            return error.UnexpectedToken;
                        },
                    };
                    const bt2 = try self.expect(.backtick); // closing backtick
                    const op_span = bt1.span.merge(bt2.span);

                    if (try self.check(.close_paren)) {
                        _ = try self.advance();
                        // (`f`) — operator as expression
                        return .{ .Var = .{ .name = op_name, .span = op_span } };
                    }

                    const right_expr = try self.parseExpr();
                    _ = try self.expect(.close_paren);
                    return .{ .RightSection = .{
                        .op = .{ .name = op_name, .span = op_span },
                        .expr = try self.allocNode(ast_mod.Expr, right_expr),
                    } };
                }

                // Unit: ()
                if (try self.check(.close_paren)) {
                    _ = try self.advance();
                    return .{ .Tuple = &.{} };
                }

                // Parse the first APP/atomic expression (not full expr, to avoid consuming infix ops for left sections)
                var first = try self.parseAppExpr();

                // Check for type annotation on the first atom: (expr :: type)
                if (try self.isTypeAnnotation()) {
                    first = try self.parseTypeAnnotation(first);
                }

                // Check for tuple: (a, b, c)
                if (try self.check(.comma)) {
                    return try self.finishTupleExpr(first);
                }

                // Check for left operator section: (expr op)
                // Handles symbol operators (varsym/consym/minus) and backtick
                // identifiers, each followed immediately by close_paren.
                const op_tag = try self.peekTag();
                if (op_tag == .varsym or op_tag == .consym or op_tag == .minus) {
                    const after_op = try self.peekAt(1);
                    if (std.meta.activeTag(after_op.token) == .close_paren) {
                        // It's a left section: (expr op)
                        const op_tok = try self.advance();
                        const op_name: []const u8 = if (op_tag == .minus)
                            "-"
                        else switch (op_tok.token) {
                            .varsym => |s| s,
                            .consym => |c| c,
                            else => unreachable,
                        };
                        _ = try self.expect(.close_paren);
                        return .{ .LeftSection = .{
                            .expr = try self.allocNode(ast_mod.Expr, first),
                            .op = .{ .name = op_name, .span = op_tok.span },
                        } };
                    }
                }
                // Backtick left section: (expr `f`)
                if (op_tag == .backtick) {
                    const id_tok2 = try self.peekAt(1);
                    const after_id = try self.peekAt(2);
                    const is_id = std.meta.activeTag(id_tok2.token) == .varid or
                        std.meta.activeTag(id_tok2.token) == .conid;
                    const is_bt2 = std.meta.activeTag(after_id.token) == .backtick;
                    const after_bt2 = try self.peekAt(3);
                    if (is_id and is_bt2 and std.meta.activeTag(after_bt2.token) == .close_paren) {
                        // Left section: (expr `f`)
                        const bt1 = try self.advance(); // opening backtick
                        const fn_id = try self.advance(); // identifier
                        const bt2 = try self.advance(); // closing backtick
                        _ = try self.expect(.close_paren);
                        const bt_name: []const u8 = switch (std.meta.activeTag(fn_id.token)) {
                            .varid => fn_id.token.varid,
                            .conid => fn_id.token.conid,
                            else => unreachable,
                        };
                        return .{ .LeftSection = .{
                            .expr = try self.allocNode(ast_mod.Expr, first),
                            .op = .{ .name = bt_name, .span = bt1.span.merge(bt2.span) },
                        } };
                    }
                }

                // Handle infix expressions inside parentheses: (a + b), (k `div` 2).
                // Use continueInfixExpr which shares the precedence-climbing logic
                // from parseInfixExpr (including backtick support) but accepts an
                // already-parsed LHS, avoiding re-parsing `first` as an app-chain.
                const paren_result = try self.continueInfixExpr(first, 0);

                // Check for backtick left section after full infix expression: (expr `f`)
                // This handles compound LHS like (x + y `div`) which wasn't caught above.
                if (try self.peekTag() == .backtick) {
                    const id_tok = try self.peekAt(1);
                    const after_id = try self.peekAt(2);
                    const is_id = std.meta.activeTag(id_tok.token) == .varid or
                        std.meta.activeTag(id_tok.token) == .conid;
                    const is_bt2 = std.meta.activeTag(after_id.token) == .backtick;
                    if (is_id and is_bt2) {
                        const after_bt2 = try self.peekAt(3);
                        if (std.meta.activeTag(after_bt2.token) == .close_paren) {
                            // Left section: (expr `f`)
                            const bt1 = try self.advance(); // opening backtick
                            const fn_id = try self.advance(); // identifier
                            const bt2 = try self.advance(); // closing backtick
                            _ = try self.expect(.close_paren);
                            const bt_name: []const u8 = switch (std.meta.activeTag(fn_id.token)) {
                                .varid => fn_id.token.varid,
                                .conid => fn_id.token.conid,
                                else => unreachable,
                            };
                            return .{ .LeftSection = .{
                                .expr = try self.allocNode(ast_mod.Expr, paren_result),
                                .op = .{ .name = bt_name, .span = bt1.span.merge(bt2.span) },
                            } };
                        }
                    }
                }

                // A tuple whose first component contains an operator only
                // becomes visible here.  The comma check above runs against
                // the *application* prefix, because parsing a full expression
                // up front would swallow the operator of a left section
                // `(x +)` — so `(a + b, c)` skips it and lands after
                // `continueInfixExpr` instead (#958).
                if (try self.check(.comma)) {
                    return try self.finishTupleExpr(paren_result);
                }

                _ = try self.expect(.close_paren);
                return .{ .Paren = try self.allocNode(ast_mod.Expr, paren_result) };
            },
            .open_bracket => {
                const open_tok = try self.advance();
                if (try self.check(.close_bracket)) {
                    _ = try self.advance();
                    return .{ .List = &.{} };
                }

                // Parse the first expression.
                const first = try self.parseExpr();

                // Arithmetic sequence: [e ..] or [e .. e']
                if (try self.match(.dotdot)) |_| {
                    if (try self.check(.close_bracket)) {
                        // [e ..]  — EnumFrom
                        const close_tok = try self.advance();
                        const span = open_tok.span.merge(close_tok.span);
                        return .{ .EnumFrom = .{
                            .from = try self.allocNode(ast_mod.Expr, first),
                            .span = span,
                        } };
                    } else {
                        // [e .. e']  — EnumFromTo
                        const to = try self.parseExpr();
                        const close_tok = try self.expect(.close_bracket);
                        const span = open_tok.span.merge(close_tok.span);
                        return .{ .EnumFromTo = .{
                            .from = try self.allocNode(ast_mod.Expr, first),
                            .to = try self.allocNode(ast_mod.Expr, to),
                            .span = span,
                        } };
                    }
                }

                // List comprehension: [e | qual, qual, ...]
                // The pipe token is `.pipe` (|).
                if (try self.check(.pipe)) {
                    _ = try self.advance(); // consume '|'
                    const qualifiers = try self.parseQualifiers();
                    const close_tok = try self.expect(.close_bracket);
                    return .{ .ListComp = .{
                        .expr = try self.allocNode(ast_mod.Expr, first),
                        .qualifiers = qualifiers,
                        .span = open_tok.span.merge(close_tok.span),
                    } };
                }

                // Either a list literal or [e, e' ..] / [e, e' .. e''].
                // Consume optional comma-separated elements.
                var items: std.ArrayListUnmanaged(ast_mod.Expr) = .empty;
                try items.append(self.allocator, first);

                while (try self.match(.comma) != null) {
                    if (try self.check(.close_bracket)) {
                        // Trailing comma — plain list
                        break;
                    }
                    const item = try self.parseExpr();
                    try items.append(self.allocator, item);

                    // After the second element check for dotdot: [e, e' ..] or [e, e' .. e'']
                    if (items.items.len == 2) {
                        if (try self.match(.dotdot)) |_| {
                            const e_from = items.items[0];
                            const e_then = items.items[1];
                            items.deinit(self.allocator);
                            if (try self.check(.close_bracket)) {
                                // [e, e' ..]  — EnumFromThen
                                const close_tok = try self.advance();
                                const span = open_tok.span.merge(close_tok.span);
                                return .{ .EnumFromThen = .{
                                    .from = try self.allocNode(ast_mod.Expr, e_from),
                                    .then = try self.allocNode(ast_mod.Expr, e_then),
                                    .span = span,
                                } };
                            } else {
                                // [e, e' .. e'']  — EnumFromThenTo
                                const e_to = try self.parseExpr();
                                const close_tok = try self.expect(.close_bracket);
                                const span = open_tok.span.merge(close_tok.span);
                                return .{ .EnumFromThenTo = .{
                                    .from = try self.allocNode(ast_mod.Expr, e_from),
                                    .then = try self.allocNode(ast_mod.Expr, e_then),
                                    .to = try self.allocNode(ast_mod.Expr, e_to),
                                    .span = span,
                                } };
                            }
                        }
                    }
                }
                _ = try self.expect(.close_bracket);
                return .{ .List = try items.toOwnedSlice(self.allocator) };
            },
            .backslash => return try self.parseLambda(),
            .kw_if => return try self.parseIf(),
            .kw_let => return try self.parseLet(),
            .kw_case => return try self.parseCase(),
            .kw_do => return try self.parseDo(),
            // Contextual keywords (as, qualified, hiding) are valid variable
            // names outside import declarations (Haskell 2010 §2.4).
            .kw_as, .kw_qualified, .kw_hiding => {
                const tok = try self.advance();
                return .{ .Var = .{ .name = Parser.contextualVarIdName(tok.token), .span = tok.span } };
            },
            else => return null,
        }
    }

    /// Parse a lambda expression: \x y z -> x + y + z
    fn parseLambda(self: *Parser) ParseError!ast_mod.Expr {
        _ = try self.expect(.backslash);
        var pats: std.ArrayListUnmanaged(ast_mod.Pattern) = .empty;
        while (!try self.check(.arrow_right)) {
            const name_tok = try self.expect(.varid);
            // Lambda patterns are only simple variable patterns
            try pats.append(self.allocator, .{ .Var = .{ .name = name_tok.token.varid, .span = name_tok.span } });
        }
        _ = try self.expect(.arrow_right);
        const body = try self.parseExpr();
        return .{ .Lambda = .{
            .patterns = try pats.toOwnedSlice(self.allocator),
            .body = try self.allocNode(ast_mod.Expr, body),
        } };
    }

    /// Parse an if expression: if cond then true_expr else false_expr
    fn parseIf(self: *Parser) ParseError!ast_mod.Expr {
        _ = try self.expect(.kw_if);
        const condition = try self.parseExpr();
        _ = try self.expect(.kw_then);
        const then_expr = try self.parseExpr();
        _ = try self.expect(.kw_else);
        const else_expr = try self.parseExpr();
        return .{ .If = .{
            .condition = try self.allocNode(ast_mod.Expr, condition),
            .then_expr = try self.allocNode(ast_mod.Expr, then_expr),
            .else_expr = try self.allocNode(ast_mod.Expr, else_expr),
        } };
    }

    /// Parse a let expression: let x = 1; y = 2 in x + y
    fn parseLet(self: *Parser) ParseError!ast_mod.Expr {
        _ = try self.expect(.kw_let);

        // Handle explicit or virtual open brace for let bindings
        if (try self.check(.open_brace) or try self.check(.v_open_brace)) {
            _ = try self.advance(); // consume { or virtual {
            var binds: std.ArrayListUnmanaged(ast_mod.Decl) = .empty;
            var fuel: usize = max_loop_iterations;
            while (true) {
                if (fuel == 0) {
                    try self.emitErrorMsg(try self.currentSpan(), "parser loop limit exceeded in let block bindings");
                    return error.InvalidSyntax;
                }
                fuel -= 1;

                if (try self.check(.close_brace) or try self.check(.v_close_brace)) {
                    _ = try self.advance(); // consume } or virtual }
                    break;
                }
                if (try self.atEnd()) break;
                const decl = try self.parseTopDecl() orelse break;
                try binds.append(self.allocator, decl);

                var semi_fuel: usize = max_loop_iterations;
                while (try self.matchSemi()) {
                    if (semi_fuel == 0) {
                        try self.emitErrorMsg(try self.currentSpan(), "parser loop limit exceeded parsing semicolons in let block");
                        return error.InvalidSyntax;
                    }
                    semi_fuel -= 1;
                }
            }
            _ = try self.expect(.kw_in);
            const body = try self.parseExpr();
            return .{ .Let = .{
                .binds = try binds.toOwnedSlice(self.allocator),
                .body = try self.allocNode(ast_mod.Expr, body),
            } };
        } else {
            // Single binding without braces: let x = 1 in x + 1
            const decl = try self.parseTopDecl() orelse {
                const got = try self.peek();
                try self.emitErrorMsg(got.span, "expected let binding");
                return error.UnexpectedToken;
            };
            var binds: std.ArrayListUnmanaged(ast_mod.Decl) = .empty;
            try binds.append(self.allocator, decl);
            _ = try self.expect(.kw_in);
            const body = try self.parseExpr();
            return .{ .Let = .{
                .binds = try binds.toOwnedSlice(self.allocator),
                .body = try self.allocNode(ast_mod.Expr, body),
            } };
        }
    }

    /// Parse a case expression: case x of { 0 -> "zero"; _ -> "other" }
    fn parseCase(self: *Parser) ParseError!ast_mod.Expr {
        _ = try self.expect(.kw_case);
        const scrutinee = try self.parseExpr();
        _ = try self.expect(.kw_of);
        _ = try self.expectOpenBrace();
        var alts: std.ArrayListUnmanaged(ast_mod.Alt) = .empty;
        const first_alt = try self.parseAlt();
        try alts.append(self.allocator, first_alt);
        // matchSemi handles both explicit ';' and virtual ';' emitted by the layout rule.
        var fuel: usize = max_loop_iterations;
        while (try self.matchSemi()) {
            if (fuel == 0) {
                try self.emitErrorMsg(try self.currentSpan(), "parser loop limit exceeded in case alternatives");
                return error.InvalidSyntax;
            }
            fuel -= 1;
            if (try self.tryParseAlt()) |alt| {
                try alts.append(self.allocator, alt);
            } else {
                // Allow trailing semicolon
                break;
            }
        }
        _ = try self.expectCloseBrace();
        return .{ .Case = .{
            .scrutinee = try self.allocNode(ast_mod.Expr, scrutinee),
            .alts = try alts.toOwnedSlice(self.allocator),
        } };
    }

    /// Parse a single case alternative: `pat -> expr [where binds]`
    /// or a guarded alternative: `pat | g1, g2 -> expr [where binds]`.
    ///
    /// Haskell 2010 §3.13.
    fn parseAlt(self: *Parser) ParseError!ast_mod.Alt {
        const pat = try self.parsePattern();
        const start = pat.getSpan();
        const rhs = if (try self.check(.pipe))
            // Guarded alternative: pat | g1, g2 -> e | g3 -> e2 ...
            try self.parseGuardedAltRhs()
        else blk: {
            // Unguarded alternative: pat -> expr
            _ = try self.expect(.arrow_right);
            const expr = try self.parseExpr();
            break :blk ast_mod.Rhs{ .UnGuarded = expr };
        };
        const where_clause = try self.parseWhereClause();
        return .{
            .pattern = pat,
            .rhs = rhs,
            .where_clause = where_clause,
            .span = start,
        };
    }

    /// Try to parse a case alternative without error
    fn tryParseAlt(self: *Parser) ParseError!?ast_mod.Alt {
        if (try self.isPatternStart()) {
            return try self.parseAlt();
        }
        return null;
    }

    /// Parse do notation: do { x <- action; return x }
    fn parseDo(self: *Parser) ParseError!ast_mod.Expr {
        _ = try self.expect(.kw_do);
        _ = try self.expectOpenBrace();
        var stmts: std.ArrayListUnmanaged(ast_mod.Stmt) = .empty;

        var fuel: usize = max_loop_iterations;
        while (true) {
            if (fuel == 0) {
                try self.emitErrorMsg(try self.currentSpan(), "parser loop limit exceeded in do block");
                return error.InvalidSyntax;
            }
            fuel -= 1;

            // Consume any leading semicolons (empty statements from layout).
            var semi_fuel: usize = max_loop_iterations;
            while (try self.matchSemi()) {
                if (semi_fuel == 0) {
                    try self.emitErrorMsg(try self.currentSpan(), "parser loop limit exceeded in do block semicolons");
                    return error.InvalidSyntax;
                }
                semi_fuel -= 1;
            }

            if (try self.checkCloseBrace()) break;
            if (try self.atEnd()) break;

            // Haskell 2010 §3.14: a do-statement is one of:
            //   let decls     — LetStmt (no "in"!)
            //   pat <- exp    — Generator
            //   exp           — plain statement
            if (try self.check(.kw_let)) {
                const let_stmt = try self.parseDoLet();
                try stmts.append(self.allocator, let_stmt);
                _ = try self.match(.semi);
                continue;
            }

            if (try self.isExprStart()) {
                // Could be a bind or a plain expression
                const expr = try self.parseExpr();
                // Check if it's a bind: pattern <- action
                if (try self.check(.arrow_left)) {
                    _ = try self.advance();
                    const action = try self.parseExpr();
                    // Extract pattern from the expression (should be a variable or wildcard)
                    const binding_pat: ast_mod.Pattern = switch (expr) {
                        .Var => |q| if (std.mem.eql(u8, q.name, "_"))
                            .{ .Wild = q.span }
                        else
                            .{ .Var = .{ .name = q.name, .span = q.span } },
                        else => {
                            try self.emitErrorMsg(expr.getSpan(), "bind pattern must be a variable");
                            return error.InvalidSyntax;
                        },
                    };
                    const gen = ast_mod.Stmt{ .Generator = .{ .pat = binding_pat, .expr = action } };
                    try stmts.append(self.allocator, gen);
                } else {
                    try stmts.append(self.allocator, .{ .Stmt = expr });
                }
                _ = try self.match(.semi);
            } else {
                break;
            }
        }
        _ = try self.expectCloseBrace();
        return .{ .Do = try stmts.toOwnedSlice(self.allocator) };
    }

    /// Parse a list of list-comprehension qualifiers separated by commas.
    ///
    /// qualifier → pat <- expr   (generator)
    ///           | let decls     (let qualifier, no 'in')
    ///           | expr          (boolean guard)
    ///
    /// Haskell 2010 §3.11
    fn parseQualifiers(self: *Parser) ParseError![]const ast_mod.Qualifier {
        var qualifiers: std.ArrayListUnmanaged(ast_mod.Qualifier) = .empty;
        const first = try self.parseQualifier();
        try qualifiers.append(self.allocator, first);
        while (try self.match(.comma) != null) {
            const q = try self.parseQualifier();
            try qualifiers.append(self.allocator, q);
        }
        return qualifiers.toOwnedSlice(self.allocator);
    }

    /// Parse a single list-comprehension qualifier.
    ///
    /// We disambiguate generator vs. guard using lookahead:
    ///   - `let` keyword → let qualifier
    ///   - parse expression, then if followed by `<-` it is a generator
    ///
    /// The let qualifier opens a layout block (like do-let) but without `in`.
    fn parseQualifier(self: *Parser) ParseError!ast_mod.Qualifier {
        // Let qualifier: let { decls }
        if (try self.check(.kw_let)) {
            _ = try self.advance(); // consume 'let'
            _ = try self.expectOpenBrace();
            var binds: std.ArrayListUnmanaged(ast_mod.Decl) = .empty;
            while (true) {
                if (try self.checkCloseBrace()) break;
                if (try self.atEnd()) break;
                const decl = try self.parseTopDecl() orelse break;
                try binds.append(self.allocator, decl);
                while (try self.matchSemi()) {}
            }
            _ = try self.expectCloseBrace();
            // Per Haskell 2010 §3.11, let qualifiers are a first-class
            // construct. We store the declarations directly in LetQualifier.
            return .{ .LetQualifier = try binds.toOwnedSlice(self.allocator) };
        }

        // Generator or guard: parse an expression first, then check for `<-`.
        //
        // For generators the left-hand side is a pattern, but since patterns
        // and expressions overlap syntactically for variable/constructor names
        // we parse an expression and convert it. Simple variables and
        // constructor patterns can be recovered from Expr nodes.
        const expr_or_pat = try self.parseExpr();

        if (try self.check(.arrow_left)) {
            _ = try self.advance(); // consume '<-'
            const gen_expr = try self.parseExpr();
            // Convert the expression to a pattern.  The common cases are:
            //   Var → Pattern.Var
            //   Con with args → Pattern.Con
            //   Tuple of vars → Pattern.Tuple
            //   Wildcard (_) is parsed as a Var named "_" — handle below.
            const gen_pat = try self.exprToPattern(expr_or_pat);
            return .{ .Generator = .{ .pat = gen_pat, .expr = gen_expr } };
        }

        // Plain boolean guard
        return .{ .Qualifier = expr_or_pat };
    }

    /// Convert an expression node to a pattern node for generator qualifiers.
    ///
    /// This is a best-effort conversion for the common cases that appear in
    /// list comprehension generators:
    ///   Var name   → Pattern.Var
    ///   Tuple      → Pattern.Tuple
    ///   Lit        → Pattern.Lit
    ///   Paren expr → Pattern.Paren
    ///   Con (App)  → Pattern.Con (constructor application)
    ///
    /// Complex patterns that require explicit pattern syntax (e.g. `(x:xs)`)
    /// must appear in a proper pattern position in a generator; those will
    /// naturally be parsed as expressions wrapping Paren which contains an
    /// InfixApp. Such cases are left for a future parser improvement.
    fn exprToPattern(self: *Parser, expr: ast_mod.Expr) ParseError!ast_mod.Pattern {
        return switch (expr) {
            .Var => |q| if (std.mem.eql(u8, q.name, "_"))
                .{ .Wild = q.span }
            else
                .{ .Var = .{ .name = q.name, .span = q.span } },
            .Lit => |l| .{ .Lit = l },
            .Tuple => |exprs| blk: {
                var pats: std.ArrayListUnmanaged(ast_mod.Pattern) = .empty;
                for (exprs) |e| {
                    const p = try self.exprToPattern(e);
                    try pats.append(self.allocator, p);
                }
                const span = if (exprs.len > 0)
                    exprs[0].getSpan().merge(exprs[exprs.len - 1].getSpan())
                else
                    self.last_span;
                break :blk .{ .Tuple = .{
                    .patterns = try pats.toOwnedSlice(self.allocator),
                    .span = span,
                } };
            },
            .Paren => |inner| blk: {
                const inner_pat = try self.exprToPattern(inner.*);
                break :blk .{ .Paren = .{
                    .pat = try self.allocNode(ast_mod.Pattern, inner_pat),
                    .span = inner.getSpan(),
                } };
            },
            .App => |app| blk: {
                // Constructor application: Con arg1 arg2
                // fn_expr must be a Var (constructor name).
                switch (app.fn_expr.*) {
                    .Var => |q| {
                        const arg_pat = try self.exprToPattern(app.arg_expr.*);
                        break :blk .{ .Con = .{
                            .name = q,
                            .args = try self.allocSlice(ast_mod.Pattern, &.{arg_pat}),
                            .span = app.fn_expr.getSpan().merge(app.arg_expr.getSpan()),
                        } };
                    },
                    else => {
                        try self.emitErrorMsg(app.fn_expr.getSpan(), "expected constructor pattern in generator");
                        return error.InvalidSyntax;
                    },
                }
            },
            .InfixApp => |infix| blk: {
                // Infix constructor: p : ps
                const left_pat = try self.exprToPattern(infix.left.*);
                const right_pat = try self.exprToPattern(infix.right.*);
                break :blk .{ .InfixCon = .{
                    .left = try self.allocNode(ast_mod.Pattern, left_pat),
                    .con = infix.op,
                    .right = try self.allocNode(ast_mod.Pattern, right_pat),
                } };
            },
            else => {
                try self.emitErrorMsg(expr.getSpan(), "invalid pattern in list comprehension generator");
                return error.InvalidSyntax;
            },
        };
    }

    /// Parse `let decls` as a do-statement (Haskell 2010 §3.14).
    ///
    /// Unlike the let-expression form (`let decls in expr`), a let-statement
    /// inside a do-block has no `in`.  The layout rule opens and closes the
    /// binding group via virtual braces, just like a let-expression binding
    /// group.
    fn parseDoLet(self: *Parser) ParseError!ast_mod.Stmt {
        _ = try self.expect(.kw_let);
        _ = try self.expectOpenBrace();

        var binds: std.ArrayListUnmanaged(ast_mod.Decl) = .empty;
        while (true) {
            if (try self.checkCloseBrace()) break;
            if (try self.atEnd()) break;
            const decl = try self.parseTopDecl() orelse break;
            try binds.append(self.allocator, decl);
            while (try self.matchSemi()) {}
        }
        _ = try self.expectCloseBrace();

        return .{ .LetStmt = try binds.toOwnedSlice(self.allocator) };
    }

    /// Check if current token could start an expression
    fn isExprStart(self: *Parser) ParseError!bool {
        const tag = try self.peekTag();
        return switch (tag) {
            .varid, .conid, .underscore, .lit_integer, .lit_float, .lit_string, .lit_char, .open_paren, .open_bracket, .minus, .backslash, .kw_if, .kw_let, .kw_case, .kw_do => true,
            else => false,
        };
    }

    // ── Pattern parsing ─────────────────────────────────────────────────

    /// Main entry point for pattern parsing.
    /// Handles: as-patterns, negation, infix constructors, bang patterns, and atomic patterns.
    pub fn parsePattern(self: *Parser) ParseError!ast_mod.Pattern {
        const start = try self.currentSpan();

        // Handle negated pattern: -x, -5, -Just 5
        if (try self.check(.minus)) {
            const minus_tok = try self.advance();
            const pat = try self.parsePattern();
            return .{ .Negate = .{
                .pat = try self.allocNode(ast_mod.Pattern, pat),
                .span = minus_tok.span.merge(pat.getSpan()),
            } };
        }

        var pat = try self.parseAtomicPattern();

        // Constructor application: Con apat apat ...
        // After parsing a bare constructor (Con with 0 args), greedily parse
        // atomic argument patterns. This implements Haskell 2010 §3.17.2:
        //   pat → gcon apat₁ … apatₖ   (arity gcon = k, k ≥ 1)
        if (pat == .Con and pat.Con.args.len == 0) {
            var args: std.ArrayListUnmanaged(ast_mod.Pattern) = .empty;
            defer args.deinit(self.allocator);

            while (try self.isPatternStart()) {
                // Peek ahead to avoid consuming an infix operator's LHS.
                // If the next pattern is followed by an infix op, stop here
                // so the infix pattern handler below can deal with it.
                const arg = try self.parseArgPattern();
                try args.append(self.allocator, arg);
            }

            if (args.items.len > 0) {
                const args_slice = try self.allocSlice(ast_mod.Pattern, args.items);
                const end_span = args.items[args.items.len - 1].getSpan();
                pat = .{ .Con = .{
                    .name = pat.Con.name,
                    .args = args_slice,
                    .span = pat.Con.span.merge(end_span),
                } };
            }
        }

        // Handle as-pattern: xs@(x:rest)
        if (try self.check(.at)) {
            _ = try self.advance();
            const right_pat = try self.parsePattern();
            // Get the variable name from the left pattern (must be a varid)
            switch (pat) {
                .Var => |v| {
                    return .{ .AsPar = .{
                        .name = v.name,
                        .name_span = v.span,
                        .pat = try self.allocNode(ast_mod.Pattern, right_pat),
                        .span = v.span.merge(right_pat.getSpan()),
                    } };
                },
                else => {
                    try self.emitErrorMsg(start, "as-pattern requires a variable name on the left of @");
                    return error.InvalidSyntax;
                },
            }
        }

        // Handle infix constructor pattern: x : xs, True && True, x `myOp` n
        // Look for operator symbols OR backtick-quoted names
        if (self.isAtomPattern(pat)) {
            if (try self.check(.backtick)) {
                // Backtick-quoted infix pattern: x `myOp` n
                _ = try self.advance(); // consume opening backtick
                const op_tok = try self.peek();
                const op_name: []const u8 = switch (std.meta.activeTag(op_tok.token)) {
                    .varid => blk: {
                        _ = try self.advance();
                        break :blk op_tok.token.varid;
                    },
                    .conid => blk: {
                        _ = try self.advance();
                        break :blk op_tok.token.conid;
                    },
                    else => {
                        try self.emitErrorMsg(op_tok.span, "expected identifier in backtick infix pattern");
                        return error.UnexpectedToken;
                    },
                };
                _ = try self.expect(.backtick); // consume closing backtick
                const right_pat = try self.parsePattern();
                return .{ .InfixCon = .{
                    .left = try self.allocNode(ast_mod.Pattern, pat),
                    .con = .{ .name = op_name, .span = op_tok.span },
                    .right = try self.allocNode(ast_mod.Pattern, right_pat),
                } };
            } else if (try self.isInfixOp()) {
                // Symbol operator: x : xs
                const tok = try self.advance();
                const op_name = Parser.getOpName(tok.token);
                const right_pat = try self.parsePattern();
                return .{ .InfixCon = .{
                    .left = try self.allocNode(ast_mod.Pattern, pat),
                    .con = .{ .name = op_name, .span = tok.span },
                    .right = try self.allocNode(ast_mod.Pattern, right_pat),
                } };
            }
        }

        return pat;
    }

    /// Try to parse a pattern without raising an error. Returns null if no pattern found.
    pub fn tryParsePattern(self: *Parser) ParseError!?ast_mod.Pattern {
        if (try self.isPatternStart()) {
            return try self.parsePattern();
        }
        return null;
    }

    /// Check if the current token could start a pattern.
    fn isPatternStart(self: *Parser) ParseError!bool {
        const tag = try self.peekTag();
        return switch (tag) {
            .varid, .conid, .underscore, .lit_integer, .lit_char, .lit_string, .minus, .open_paren, .open_bracket, .bang => true,
            // Contextual keywords (as, qualified, hiding) are valid variable
            // names outside import declarations (Haskell 2010 §2.4).
            .kw_as, .kw_qualified, .kw_hiding => true,
            else => false,
        };
    }

    /// Check if current is an infix operator (varsym or consym).
    fn isInfixOp(self: *Parser) ParseError!bool {
        const tag = try self.peekTag();
        return Parser.isOpTag(tag);
    }

    /// Check if a pattern is an "atom" pattern (can appear on left of infix op).
    fn isAtomPattern(_: *Parser, pat: ast_mod.Pattern) bool {
        return switch (pat) {
            .Var, .Con, .Lit, .Wild, .Paren, .Bang, .Tuple, .List => true,
            else => false,
        };
    }

    /// Parse an atomic pattern (apat in Haskell 2010 §3.17.2).
    /// For constructors, this parses only the bare name (+ optional record syntax),
    /// NOT positional arguments. Constructor application (e.g. `Just x`) is handled
    /// by `parsePattern`, which calls this and then greedily parses apat arguments.
    /// This distinction is critical for function bindings: in `f True x = ...`,
    /// `True` and `x` are both apats — arguments to `f`, not `True`.
    fn parseAtomicPattern(self: *Parser) ParseError!ast_mod.Pattern {
        const start = try self.currentSpan();

        // Handle bang pattern: !x, !(Just y) (GHC extension - strictness annotation)
        if (try self.check(.bang)) {
            _ = try self.advance(); // consume "!"
            const pat = try self.parseAtomicPattern();
            return .{ .Bang = .{
                .pat = try self.allocNode(ast_mod.Pattern, pat),
                .span = start.merge(pat.getSpan()),
            } };
        }

        const tag = try self.peekTag();
        return switch (tag) {
            .varid => try self.parseVarPattern(),
            .conid => try self.parseBareConPattern(),
            .underscore => try self.parseWildPattern(),
            .lit_integer, .lit_char, .lit_string => try self.parseLitPattern(),
            .open_paren => try self.parseParenOrTuplePattern(),
            .open_bracket => try self.parseListPattern(),
            // Contextual keywords (as, qualified, hiding) are valid variable
            // names outside import declarations (Haskell 2010 §2.4).
            .kw_as, .kw_qualified, .kw_hiding => {
                const tok = try self.advance();
                const name = Parser.contextualVarIdName(tok.token);
                return .{ .Var = .{ .name = name, .span = tok.span } };
            },
            else => {
                const got = try self.peek();
                try self.emitErrorMsg(got.span, "expected pattern");
                return error.UnexpectedToken;
            },
        };
    }

    /// Parse variable pattern: x, foo, bar'
    fn parseVarPattern(self: *Parser) ParseError!ast_mod.Pattern {
        const tok = try self.expect(.varid);
        return .{ .Var = .{ .name = tok.token.varid, .span = tok.span } };
    }

    /// Parse a bare constructor pattern: just the name, plus optional record syntax.
    /// Does NOT parse positional arguments — that's handled by `parsePattern`.
    /// Used by `parseAtomicPattern` to ensure function argument patterns (apat)
    /// don't greedily consume following patterns as constructor arguments.
    fn parseBareConPattern(self: *Parser) ParseError!ast_mod.Pattern {
        const tok = try self.expect(.conid);

        // Check for record pattern: Con { field = pat, ... }
        if (try self.check(.open_brace)) {
            return try self.parseRecordPat(tok.token.conid, tok.span);
        }

        // Return a bare constructor with no arguments.
        return .{ .Con = .{
            .name = .{ .name = tok.token.conid, .span = tok.span },
            .args = &.{},
            .span = tok.span,
        } };
    }

    /// Parse wildcard pattern: _
    fn parseWildPattern(self: *Parser) ParseError!ast_mod.Pattern {
        const tok = try self.expect(.underscore);
        return .{ .Wild = tok.span };
    }

    /// Parse literal pattern: 42, 'a', "hello"
    fn parseLitPattern(self: *Parser) ParseError!ast_mod.Pattern {
        const tag = try self.peekTag();
        return switch (tag) {
            .lit_integer => {
                const tok = try self.advance();
                return .{ .Lit = .{ .Int = .{ .value = tok.token.lit_integer, .span = tok.span } } };
            },
            .lit_char => {
                const tok = try self.advance();
                return .{ .Lit = .{ .Char = .{ .value = tok.token.lit_char, .span = tok.span } } };
            },
            .lit_string => {
                const tok = try self.advance();
                return .{ .Lit = .{ .String = .{ .value = tok.token.lit_string, .span = tok.span } } };
            },
            else => unreachable,
        };
    }

    /// Parse parenthesized pattern or tuple: (Just x), (a, b, c), ()
    fn parseParenOrTuplePattern(self: *Parser) ParseError!ast_mod.Pattern {
        const open_tok = try self.expect(.open_paren);

        // Check for unit pattern: ()
        if (try self.check(.close_paren)) {
            const close_tok = try self.advance();
            return .{ .Tuple = .{ .patterns = &.{}, .span = open_tok.span.merge(close_tok.span) } };
        }

        // Parse first pattern
        const first = try self.parsePattern();

        // Check if this is a tuple: check for comma after first pattern
        if (try self.check(.comma)) {
            // Tuple pattern: (a, b, c)
            var patterns: std.ArrayListUnmanaged(ast_mod.Pattern) = .empty;
            try patterns.append(self.allocator, first);

            while (try self.check(.comma)) {
                _ = try self.advance();
                const pat = try self.parsePattern();
                try patterns.append(self.allocator, pat);
            }

            const close_tok = try self.expect(.close_paren);
            return .{ .Tuple = .{
                .patterns = try self.allocSlice(ast_mod.Pattern, patterns.items),
                .span = open_tok.span.merge(close_tok.span),
            } };
        }

        // Single parenthesized pattern: (Just x)
        const close_tok = try self.expect(.close_paren);
        return .{ .Paren = .{
            .pat = try self.allocNode(ast_mod.Pattern, first),
            .span = open_tok.span.merge(close_tok.span),
        } };
    }

    /// Parse list pattern: [], [x, y], [x:xs]
    fn parseListPattern(self: *Parser) ParseError!ast_mod.Pattern {
        const open_tok = try self.expect(.open_bracket);

        // Check for empty list: []
        if (try self.check(.close_bracket)) {
            const close_tok = try self.advance();
            return .{ .List = .{ .patterns = &.{}, .span = open_tok.span.merge(close_tok.span) } };
        }

        // Parse first pattern
        const first = try self.parsePattern();

        // Check for cons pattern: [x:xs]
        // The : is tokenized as consym
        if (try self.check(.consym)) {
            const cons_tok = try self.advance();
            // Verify it's actually the : operator (could be other consyms like :+:)
            if (std.mem.eql(u8, cons_tok.token.consym, ":")) {
                const rest = try self.parsePattern();
                _ = try self.expect(.close_bracket);

                // Create an InfixCon pattern with : operator
                // Note: InfixCon derives its span from left/right
                return .{ .InfixCon = .{
                    .left = try self.allocNode(ast_mod.Pattern, first),
                    .con = .{ .name = ":", .span = cons_tok.span },
                    .right = try self.allocNode(ast_mod.Pattern, rest),
                } };
            } else {
                // Got a consym other than :, treat as regular list with operator
                // For now, error out since this is unusual
                try self.emitErrorMsg(cons_tok.span, "expected : for list cons, got other constructor operator");
                return error.UnexpectedToken;
            }
        }

        // Regular list pattern: [x, y, z]
        var patterns: std.ArrayListUnmanaged(ast_mod.Pattern) = .empty;
        try patterns.append(self.allocator, first);

        while (try self.check(.comma)) {
            _ = try self.advance();
            const pat = try self.parsePattern();
            try patterns.append(self.allocator, pat);
        }

        const close_tok = try self.expect(.close_bracket);
        return .{ .List = .{
            .patterns = try self.allocSlice(ast_mod.Pattern, patterns.items),
            .span = open_tok.span.merge(close_tok.span),
        } };
    }

    /// Parse record pattern: Con { field = pat, ... }
    /// Supports field punning: `Point { x, y = 5 }` where x is equivalent to `x = x`
    fn parseRecordPat(self: *Parser, con_name: []const u8, con_span: SourceSpan) ParseError!ast_mod.Pattern {
        _ = try self.expect(.open_brace);

        var fields: std.ArrayListUnmanaged(ast_mod.FieldPattern) = .empty;
        while (true) {
            // Check for end of record pattern
            if (try self.match(.close_brace)) |_| break;

            // Parse field name (varid)
            const field_tok = try self.expect(.varid);
            const field_name = field_tok.token.varid;

            // Check for field punning or explicit pattern
            const field_pat: ?ast_mod.Pattern = if (try self.match(.equals)) |_| blk: {
                // Explicit pattern: field = pat
                const pat = try self.parseArgPattern();
                break :blk pat;
            } else null;
            // Field punning (field_pat == null): field -> binds variable `field`

            try fields.append(self.allocator, .{
                .field_name = field_name,
                .pat = field_pat,
            });

            // Check for comma separator
            if (try self.match(.comma) == null) {
                // No comma, but we haven't seen close brace yet - error
                if (!try self.check(.close_brace)) {
                    try self.emitErrorMsg(field_tok.span, "expected ',' or '}' in record pattern");
                    return error.UnexpectedToken;
                }
            }
        }

        const close_span = try self.currentSpan();
        const qname = ast_mod.QName{ .name = con_name, .span = con_span };
        return .{ .RecPat = .{
            .con = qname,
            .fields = try fields.toOwnedSlice(self.allocator),
            .span = con_span.merge(close_span),
        } };
    }

    /// Parse record construction: Con { field = expr, ... }
    /// Supports field punning: `Person { name, age = 25 }`
    fn parseRecordCon(self: *Parser, con_name: []const u8, con_span: SourceSpan) ParseError!ast_mod.Expr {
        _ = try self.expect(.open_brace);

        var fields: std.ArrayListUnmanaged(ast_mod.FieldUpdate) = .empty;
        while (true) {
            // Check for end of record
            if (try self.match(.close_brace)) |_| break;

            // Parse field name (varid)
            const field_tok = try self.expect(.varid);
            const field_name = field_tok.token.varid;

            // Check for field punning or explicit value
            const field_val = if (try self.check(.equals)) blk: {
                _ = try self.advance(); // consume equals
                // Explicit value: field = expr
                const expr = try self.parseExpr();
                break :blk expr;
            } else blk: {
                // Field punning: field -> field
                // The field value is a variable with the same name
                break :blk ast_mod.Expr{ .Var = .{ .name = field_name, .span = field_tok.span } };
            };

            try fields.append(self.allocator, .{
                .field_name = field_name,
                .expr = field_val,
            });

            // Check for comma separator
            if (try self.match(.comma) == null) {
                // No comma, but we haven't seen close brace yet - error
                if (!try self.check(.close_brace)) {
                    try self.emitErrorMsg(field_tok.span, "expected ',' or '}' in record");
                    return error.UnexpectedToken;
                }
            }
        }

        const qname = ast_mod.QName{ .name = con_name, .span = con_span };
        return .{ .RecordCon = .{
            .con = qname,
            .fields = try fields.toOwnedSlice(self.allocator),
        } };
    }

    /// Parse record update: expr { field = value, ... }
    /// The opening brace has already been consumed.
    fn parseRecordUpdate(self: *Parser, rec_expr: ast_mod.Expr) ParseError!ast_mod.Expr {
        const open_brace = try self.expect(.open_brace);
        const start_span = open_brace.span;

        var fields: std.ArrayListUnmanaged(ast_mod.FieldUpdate) = .empty;
        while (true) {
            const close_tok = try self.match(.close_brace);
            if (close_tok) |tok| {
                // Construct span from start of expression to closing brace
                const span = rec_expr.getSpan().merge(tok.span);
                const rec_node = try self.allocNode(ast_mod.Expr, rec_expr);
                return .{ .RecordUpdate = .{
                    .expr = rec_node,
                    .fields = try fields.toOwnedSlice(self.allocator),
                    .span = span,
                } };
            }

            // Parse field name (varid)
            const field_tok = try self.expect(.varid);
            const field_name = field_tok.token.varid;

            // Record update doesn't support field punning - must have explicit value
            _ = try self.expect(.equals);
            const expr = try self.parseExpr();

            try fields.append(self.allocator, .{
                .field_name = field_name,
                .expr = expr,
            });

            // Check for comma separator
            if (try self.match(.comma) == null) {
                if (!try self.check(.close_brace)) {
                    try self.emitErrorMsg(field_tok.span, "expected ',' or '}' in record update");
                    return error.UnexpectedToken;
                }
            }
        }

        const rec_node = try self.allocNode(ast_mod.Expr, rec_expr);
        return .{
            .RecordUpdate = .{
                .expr = rec_node,
                .fields = try fields.toOwnedSlice(self.allocator),
                .span = start_span, // Fallback - shouldn't reach here
            },
        };
    }

    /// Legacy function for backward compatibility. Tries to parse an atomic pattern.
    /// Used for function arguments in value declarations.
    fn tryParseAtomicPattern(self: *Parser) ParseError!?ast_mod.Pattern {
        if (try self.isPatternStart()) {
            return try self.parseAtomicPattern();
        }
        return null;
    }

    /// Parse an argument pattern (apat per Haskell 2010 §3.17.2).
    ///
    /// An apat is an atomic pattern with an optional as-pattern suffix:
    ///   var [ @ apat ]   — as-pattern
    ///   gcon             — constructor (nullary)
    ///   literal
    ///   _                — wildcard
    ///   ( pat )          — parenthesized
    ///   ( pat1, ... )    — tuple
    ///   [ pat1, ... ]    — list
    ///
    /// Unlike `parsePattern`, this does NOT consume infix constructor operators
    /// (`:`, `||`, etc.), making it safe to use for function arguments and
    /// constructor arguments where the caller owns the infix level.
    fn parseArgPattern(self: *Parser) ParseError!ast_mod.Pattern {
        const atom = try self.parseAtomicPattern();

        // Check for as-pattern: var@apat
        if (atom == .Var and try self.check(.at)) {
            _ = try self.advance(); // consume @
            const rhs = try self.parseArgPattern();
            return .{ .AsPar = .{
                .name = atom.Var.name,
                .name_span = atom.Var.span,
                .pat = try self.allocNode(ast_mod.Pattern, rhs),
                .span = atom.Var.span.merge(rhs.getSpan()),
            } };
        }

        return atom;
    }

    /// Try to parse an argument pattern; returns null if no pattern starts here.
    fn tryParseArgPattern(self: *Parser) ParseError!?ast_mod.Pattern {
        if (try self.isPatternStart()) {
            return try self.parseArgPattern();
        }
        return null;
    }

    // ── Allocation helpers ─────────────────────────────────────────────

    fn allocNode(self: *Parser, comptime T: type, value: T) ParseError!*const T {
        const ptr = try self.allocator.create(T);
        ptr.* = value;
        return ptr;
    }

    fn allocSlice(self: *Parser, comptime T: type, items: []const T) ParseError![]const T {
        return self.allocator.dupe(T, items);
    }
};

// ── Tests ──────────────────────────────────────────────────────────────

fn testSpan() SourceSpan {
    return SourceSpan.init(SourcePos.init(1, 1, 1), SourcePos.init(1, 1, 1));
}

/// Helper to create a Parser from source text for testing.
fn initTestParser(
    allocator: std.mem.Allocator,
    source: []const u8,
    lexer: *Lexer,
    layout: *LayoutProcessor,
    diags: *DiagnosticCollector,
) Parser {
    lexer.* = Lexer.init(allocator, source, 1);
    layout.* = LayoutProcessor.init(allocator, lexer);
    diags.* = DiagnosticCollector.init();
    layout.setDiagnostics(diags);
    return Parser.init(allocator, layout, diags) catch |err| switch (err) {
        error.OutOfMemory => @panic("OOM in initTestParser"),
        error.UnexpectedToken, error.UnexpectedEOF, error.InvalidSyntax => @panic("parse error in initTestParser"),
    };
}

test "Parser.peek returns current token without consuming" {
    const allocator = std.testing.allocator;
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    var parser = initTestParser(allocator, "module Main where", &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer diags.deinit(allocator);

    const tok1 = try parser.peek();
    const tok2 = try parser.peek();
    // Peeking twice should return the same token
    try std.testing.expectEqual(
        std.meta.activeTag(tok1.token),
        std.meta.activeTag(tok2.token),
    );
}

test "Parser.advance consumes tokens in order" {
    const allocator = std.testing.allocator;
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    var parser = initTestParser(allocator, "module Main where", &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer diags.deinit(allocator);

    const tok1 = try parser.advance();
    try std.testing.expectEqual(TokenTag.kw_module, std.meta.activeTag(tok1.token));

    const tok2 = try parser.advance();
    try std.testing.expectEqual(TokenTag.conid, std.meta.activeTag(tok2.token));
    tok2.token.deinit(allocator);

    const tok3 = try parser.advance();
    try std.testing.expectEqual(TokenTag.kw_where, std.meta.activeTag(tok3.token));
}

test "Parser.check returns true for matching tag" {
    const allocator = std.testing.allocator;
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    var parser = initTestParser(allocator, "module Main where", &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer diags.deinit(allocator);

    try std.testing.expect(try parser.check(.kw_module));
    try std.testing.expect(!try parser.check(.kw_where));
}

test "Parser.expect succeeds on correct token" {
    const allocator = std.testing.allocator;
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    var parser = initTestParser(allocator, "module Main where", &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer diags.deinit(allocator);

    const tok = try parser.expect(.kw_module);
    try std.testing.expectEqual(TokenTag.kw_module, std.meta.activeTag(tok.token));
}

test "Parser.expect fails on wrong token and emits diagnostic" {
    const allocator = std.testing.allocator;
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    var parser = initTestParser(allocator, "module Main where", &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer {
        // Free diagnostic messages
        for (diags.diagnostics.items) |d| {
            allocator.free(d.message);
        }
        diags.deinit(allocator);
    }

    const result = parser.expect(.kw_where);
    try std.testing.expectError(error.UnexpectedToken, result);
    try std.testing.expect(diags.hasErrors());
}

test "Parser.match returns null on mismatch without error" {
    const allocator = std.testing.allocator;
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    var parser = initTestParser(allocator, "module Main where", &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer diags.deinit(allocator);

    const result = try parser.match(.kw_where);
    try std.testing.expect(result == null);
    try std.testing.expect(!diags.hasErrors());
    // Token was not consumed
    try std.testing.expect(try parser.check(.kw_module));
}

test "Parser.peekAt provides lookahead" {
    const allocator = std.testing.allocator;
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    var parser = initTestParser(allocator, "module Main where", &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer diags.deinit(allocator);

    const tok0 = try parser.peekAt(0);
    const tok1 = try parser.peekAt(1);
    try std.testing.expectEqual(TokenTag.kw_module, std.meta.activeTag(tok0.token));
    try std.testing.expectEqual(TokenTag.conid, std.meta.activeTag(tok1.token));
}

test "Parser.synchronize skips to next declaration boundary" {
    const allocator = std.testing.allocator;
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    // "foo bar baz" gets wrapped in virtual braces by layout processor.
    // After consuming the v_open_brace, synchronize should skip tokens
    // until it hits the v_close_brace.
    var parser = initTestParser(allocator, "foo bar baz", &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer diags.deinit(allocator);

    _ = try parser.expectOpenBrace(); // consume virtual {
    try parser.synchronize(); // skips foo, bar, baz — stops at virtual }
    try std.testing.expect(try parser.checkCloseBrace());
}

test "Parser.spanFrom creates merged span" {
    const allocator = std.testing.allocator;
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    var parser = initTestParser(allocator, "module Main where", &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer diags.deinit(allocator);

    const start = (try parser.peek()).span;
    _ = try parser.advance(); // module
    const tok = try parser.advance(); // Main
    tok.token.deinit(allocator);
    const span = parser.spanFrom(start);
    // Span should cover from "module" to "Main"
    try std.testing.expectEqual(@as(u32, 1), span.start.column);
    try std.testing.expect(span.end.column > span.start.column);
}

test "Parser.layoutBlock parses semicolon-separated items" {
    const allocator = std.testing.allocator;
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    // "x\ny\nz" — the layout processor will insert virtual braces and semis
    var parser = initTestParser(allocator, "x\ny\nz", &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer diags.deinit(allocator);

    const parseVarId = struct {
        fn f(p: *Parser) ParseError!?[]const u8 {
            const tok = try p.match(.varid) orelse return null;
            return tok.token.varid;
        }
    }.f;

    const items = try parser.layoutBlock([]const u8, parseVarId);
    defer allocator.free(items);

    try std.testing.expectEqual(@as(usize, 3), items.len);
    try std.testing.expectEqualStrings("x", items[0]);
    try std.testing.expectEqualStrings("y", items[1]);
    try std.testing.expectEqualStrings("z", items[2]);
}

test "Parser.expectOpenBrace accepts virtual braces" {
    const allocator = std.testing.allocator;
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    // Simple input that triggers a virtual open brace at the start
    var parser = initTestParser(allocator, "x", &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer diags.deinit(allocator);

    const tok = try parser.expectOpenBrace();
    try std.testing.expectEqual(TokenTag.v_open_brace, std.meta.activeTag(tok.token));
}

test "Parser.checkSemi detects virtual semicolons" {
    const allocator = std.testing.allocator;
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    var parser = initTestParser(allocator, "x\ny", &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer diags.deinit(allocator);

    _ = try parser.expectOpenBrace(); // virtual {
    _ = try parser.advance(); // x
    // Next should be a virtual semicolon
    try std.testing.expect(try parser.checkSemi());
}

// ── Infix expression tests ─────────────────────────────────────────

/// Helper: parse `module M where\n<source>` and return the RHS expression
/// of the first FunBind declaration. Uses an ArenaAllocator wrapping
/// std.testing.allocator so all AST nodes are freed automatically.
fn parseTestExpr(
    arena: *std.heap.ArenaAllocator,
    source: []const u8,
) !ast_mod.Expr {
    const allocator = arena.allocator();
    const full = try std.fmt.allocPrint(allocator, "module M where\n{s}", .{source});
    var lexer = Lexer.init(allocator, full, 1);
    var layout = LayoutProcessor.init(allocator, &lexer);
    var diags = DiagnosticCollector.init();
    layout.setDiagnostics(&diags);
    var parser = Parser.init(allocator, &layout, &diags) catch |err| switch (err) {
        error.OutOfMemory => @panic("OOM in parseTestExpr"),
        error.UnexpectedToken, error.UnexpectedEOF, error.InvalidSyntax => @panic("parse error in parseTestExpr"),
    };
    const mod = try parser.parseModule();

    const decl = mod.declarations[0];
    if (decl != .FunBind) {
        @panic("parseTestExpr: Expected FunBind");
    }

    const rhs = decl.FunBind.equations[0].rhs;
    return rhs.UnGuarded;
}

test "infix: precedence — 1 + 2 * 3 parses as 1 + (2 * 3)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const top = try parseTestExpr(&arena, "x = 1 + 2 * 3");

    // Top level: InfixApp(1, +, InfixApp(2, *, 3))
    try std.testing.expect(top == .InfixApp);
    try std.testing.expectEqualStrings("+", top.InfixApp.op.name);

    // Left: literal 1
    try std.testing.expect(top.InfixApp.left.* == .Lit);

    // Right: InfixApp(2, *, 3)
    const right = top.InfixApp.right.*;
    try std.testing.expect(right == .InfixApp);
    try std.testing.expectEqualStrings("*", right.InfixApp.op.name);
}

test "infix: left associativity — 1 + 2 + 3 parses as (1 + 2) + 3" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const top = try parseTestExpr(&arena, "x = 1 + 2 + 3");

    // Top: InfixApp(InfixApp(1, +, 2), +, 3)
    try std.testing.expect(top == .InfixApp);
    try std.testing.expectEqualStrings("+", top.InfixApp.op.name);

    // Right: literal 3
    try std.testing.expect(top.InfixApp.right.* == .Lit);

    // Left: InfixApp(1, +, 2)
    const left = top.InfixApp.left.*;
    try std.testing.expect(left == .InfixApp);
    try std.testing.expectEqualStrings("+", left.InfixApp.op.name);
}

test "infix: right associativity — a ++ b ++ c parses as a ++ (b ++ c)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const top = try parseTestExpr(&arena, "x = a ++ b ++ c");

    // Top: InfixApp(a, ++, InfixApp(b, ++, c))
    try std.testing.expect(top == .InfixApp);
    try std.testing.expectEqualStrings("++", top.InfixApp.op.name);

    // Left: Var "a"
    try std.testing.expect(top.InfixApp.left.* == .Var);

    // Right: InfixApp(b, ++, c)
    const right = top.InfixApp.right.*;
    try std.testing.expect(right == .InfixApp);
    try std.testing.expectEqualStrings("++", right.InfixApp.op.name);
}

test "infix: mixed precedence — 1 + 2 * 3 + 4 parses as (1 + (2 * 3)) + 4" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const top = try parseTestExpr(&arena, "x = 1 + 2 * 3 + 4");

    // Top: InfixApp(InfixApp(1, +, InfixApp(2, *, 3)), +, 4)
    try std.testing.expect(top == .InfixApp);
    try std.testing.expectEqualStrings("+", top.InfixApp.op.name);

    // Right: literal 4
    try std.testing.expect(top.InfixApp.right.* == .Lit);

    // Left: InfixApp(1, +, InfixApp(2, *, 3))
    const left = top.InfixApp.left.*;
    try std.testing.expect(left == .InfixApp);
    try std.testing.expectEqualStrings("+", left.InfixApp.op.name);
    try std.testing.expect(left.InfixApp.right.* == .InfixApp);
    try std.testing.expectEqualStrings("*", left.InfixApp.right.InfixApp.op.name);
}

test "infix: function application binds tighter — f x + g y" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const top = try parseTestExpr(&arena, "z = f x + g y");

    // Top: InfixApp(App(f, x), +, App(g, y))
    try std.testing.expect(top == .InfixApp);
    try std.testing.expectEqualStrings("+", top.InfixApp.op.name);

    // Left: App(f, x)
    try std.testing.expect(top.InfixApp.left.* == .App);

    // Right: App(g, y)
    try std.testing.expect(top.InfixApp.right.* == .App);
}

test "infix: dollar has lowest precedence — f $ x + y" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const top = try parseTestExpr(&arena, "z = f $ x + y");

    // Top: InfixApp(f, $, InfixApp(x, +, y))
    try std.testing.expect(top == .InfixApp);
    try std.testing.expectEqualStrings("$", top.InfixApp.op.name);

    // Left: Var "f"
    try std.testing.expect(top.InfixApp.left.* == .Var);

    // Right: InfixApp(x, +, y)
    const right = top.InfixApp.right.*;
    try std.testing.expect(right == .InfixApp);
    try std.testing.expectEqualStrings("+", right.InfixApp.op.name);
}

test "infix: negation as prefix — -x binds as Negate" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const top = try parseTestExpr(&arena, "z = -x");

    // Top: Negate(Var "x")
    try std.testing.expect(top == .Negate);
    try std.testing.expect(top.Negate.* == .Var);
}

test "infix: unknown operator defaults to infixl 9" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const top = try parseTestExpr(&arena, "z = a <+> b");

    // Top: InfixApp(a, <+>, b)
    try std.testing.expect(top == .InfixApp);
    try std.testing.expectEqualStrings("<+>", top.InfixApp.op.name);
}

test "infix: parenthesized subexpression — (1 + 2) * 3" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const top = try parseTestExpr(&arena, "x = (1 + 2) * 3");

    // Top: InfixApp(Paren(InfixApp(1, +, 2)), *, 3)
    try std.testing.expect(top == .InfixApp);
    try std.testing.expectEqualStrings("*", top.InfixApp.op.name);

    // Left: Paren
    try std.testing.expect(top.InfixApp.left.* == .Paren);
    // Inside paren: InfixApp(1, +, 2)
    const inner = top.InfixApp.left.Paren.*;
    try std.testing.expect(inner == .InfixApp);
    try std.testing.expectEqualStrings("+", inner.InfixApp.op.name);
}

test "infix: exponentiation is right-assoc prec 8 — 2 ^ 3 ^ 4" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const top = try parseTestExpr(&arena, "x = 2 ^ 3 ^ 4");

    // Top: InfixApp(2, ^, InfixApp(3, ^, 4)) — right-assoc
    try std.testing.expect(top == .InfixApp);
    try std.testing.expectEqualStrings("^", top.InfixApp.op.name);
    try std.testing.expect(top.InfixApp.left.* == .Lit);
    const right = top.InfixApp.right.*;
    try std.testing.expect(right == .InfixApp);
    try std.testing.expectEqualStrings("^", right.InfixApp.op.name);
}

test "infix: exponentiation binds tighter than multiply — 2 * 3 ^ 4" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const top = try parseTestExpr(&arena, "x = 2 * 3 ^ 4");

    // Top: InfixApp(2, *, InfixApp(3, ^, 4))
    try std.testing.expect(top == .InfixApp);
    try std.testing.expectEqualStrings("*", top.InfixApp.op.name);
    try std.testing.expect(top.InfixApp.left.* == .Lit);
    const right = top.InfixApp.right.*;
    try std.testing.expect(right == .InfixApp);
    try std.testing.expectEqualStrings("^", right.InfixApp.op.name);
}

// ── Type expression tests (Issue #32) ───────────────────────────────────

/// Helper function to parse a type from a simple signature
fn parseTestType(allocator: std.mem.Allocator, signature: []const u8) !ast_mod.Type {
    var lexer: Lexer = undefined;
    var layout: LayoutProcessor = undefined;
    var diags: DiagnosticCollector = undefined;
    var parser = initTestParser(allocator, signature, &lexer, &layout, &diags);
    defer parser.deinit();
    defer layout.deinit();
    defer diags.deinit(allocator);

    const module = try parser.parseModule();
    if (module.declarations.len == 0)
        return error.UnexpectedToken;

    const decl = module.declarations[0];
    if (decl != .TypeSig)
        return error.UnexpectedToken;

    return decl.TypeSig.type;
}

test "type: type variable" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: a");
    try std.testing.expect(ty == .Var);
    try std.testing.expectEqualStrings("a", ty.Var);
}

test "type: type constructor" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: Int");
    try std.testing.expect(ty == .Con);
    try std.testing.expectEqualStrings("Int", ty.Con.name);
}

test "type: qualified type constructor" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: Data.Map.Map");
    try std.testing.expect(ty == .Con);
    // For now, qualified names are stored as a single conid token (the full name)
    // Future work could split this into module_name and name components
    try std.testing.expectEqualStrings("Data.Map.Map", ty.Con.name);
}

test "type: type application" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: Maybe Int");
    try std.testing.expect(ty == .App);
    try std.testing.expectEqual(2, ty.App.len);
    try std.testing.expect(ty.App[0].* == .Con);
    try std.testing.expectEqualStrings("Maybe", ty.App[0].Con.name);
    try std.testing.expect(ty.App[1].* == .Con);
    try std.testing.expectEqualStrings("Int", ty.App[1].Con.name);
}

test "type: type application with multiple args" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: Either String Int");
    try std.testing.expect(ty == .App);
    try std.testing.expectEqual(3, ty.App.len);
}

test "type: nested type application" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: Maybe [Int]");
    try std.testing.expect(ty == .App);
    try std.testing.expectEqual(2, ty.App.len);
    try std.testing.expect(ty.App[0].* == .Con);
    try std.testing.expectEqualStrings("Maybe", ty.App[0].Con.name);
    try std.testing.expect(ty.App[1].* == .List);
}

test "type: simple function type" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: Int -> String");
    try std.testing.expect(ty == .Fun);
    try std.testing.expectEqual(2, ty.Fun.len);
    try std.testing.expect(ty.Fun[0].* == .Con);
    try std.testing.expectEqualStrings("Int", ty.Fun[0].Con.name);
    try std.testing.expect(ty.Fun[1].* == .Con);
    try std.testing.expectEqualStrings("String", ty.Fun[1].Con.name);
}

test "type: multi-argument function (right-associative)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: Int -> Int -> Int");
    try std.testing.expect(ty == .Fun);
    // Int -> (Int -> Int) is right-associative, so 2 elements at top level
    try std.testing.expectEqual(2, ty.Fun.len);
    try std.testing.expect(ty.Fun[0].* == .Con);
    try std.testing.expectEqualStrings("Int", ty.Fun[0].Con.name);
    try std.testing.expect(ty.Fun[1].* == .Fun);
    try std.testing.expectEqual(2, ty.Fun[1].Fun.len);
}

test "type: unit type" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: ()");
    try std.testing.expect(ty == .Tuple);
    try std.testing.expectEqual(0, ty.Tuple.len);
}

test "type: tuple type" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: (Int, String)");
    try std.testing.expect(ty == .Tuple);
    try std.testing.expectEqual(2, ty.Tuple.len);
    try std.testing.expect(ty.Tuple[0].* == .Con);
    try std.testing.expectEqualStrings("Int", ty.Tuple[0].Con.name);
    try std.testing.expect(ty.Tuple[1].* == .Con);
    try std.testing.expectEqualStrings("String", ty.Tuple[1].Con.name);
}

test "type: triple tuple" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: (Int, String, Bool)");
    try std.testing.expect(ty == .Tuple);
    try std.testing.expectEqual(3, ty.Tuple.len);
}

test "type: list type" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: [Int]");
    try std.testing.expect(ty == .List);
    try std.testing.expect(ty.List.* == .Con);
    try std.testing.expectEqualStrings("Int", ty.List.Con.name);
}

test "type: nested list type" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: [[Int]]");
    try std.testing.expect(ty == .List);
    try std.testing.expect(ty.List.* == .List);
}

test "type: parenthesized type" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: (Maybe Int)");
    try std.testing.expect(ty == .Paren);
    try std.testing.expect(ty.Paren.* == .App);
}

test "type: forall quantification" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: forall a. a -> a");
    try std.testing.expect(ty == .Forall);
    try std.testing.expectEqual(1, ty.Forall.tyvars.len);
    try std.testing.expectEqualStrings("a", ty.Forall.tyvars[0]);
    try std.testing.expect(ty.Forall.type.* == .Fun);
}

test "type: forall with multiple type variables" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: forall a b. a -> b -> a");
    try std.testing.expect(ty == .Forall);
    try std.testing.expectEqual(2, ty.Forall.tyvars.len);
    try std.testing.expectEqualStrings("a", ty.Forall.tyvars[0]);
    try std.testing.expectEqualStrings("b", ty.Forall.tyvars[1]);
}

test "type: type context with single constraint" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: Eq a => a -> a");
    try std.testing.expect(ty == .Forall);
    try std.testing.expect(ty.Forall.context != null);
    const ctx = ty.Forall.context.?;
    try std.testing.expectEqual(1, ctx.constraints.len);
    try std.testing.expectEqualStrings("Eq", ctx.constraints[0].class_name);
    try std.testing.expectEqual(1, ctx.constraints[0].types.len);
    try std.testing.expect(ctx.constraints[0].types[0] == .Var);
}

test "type: type context with multiple constraints" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: (Eq a, Show a) => a -> String");
    try std.testing.expect(ty == .Forall);
    try std.testing.expect(ty.Forall.context != null);
    const ctx = ty.Forall.context.?;
    try std.testing.expectEqual(2, ctx.constraints.len);
    try std.testing.expectEqualStrings("Eq", ctx.constraints[0].class_name);
    try std.testing.expectEqualStrings("Show", ctx.constraints[1].class_name);
}

test "type: type context with forall" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: forall a. Eq a => a -> a");
    try std.testing.expect(ty == .Forall);
    try std.testing.expectEqual(1, ty.Forall.tyvars.len);
    try std.testing.expect(ty.Forall.context != null);
}

test "type: complex type: forall with context and nested types" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: forall m a. (Monad m) => m a -> m a");
    try std.testing.expect(ty == .Forall);
    try std.testing.expectEqual(2, ty.Forall.tyvars.len);
    try std.testing.expect(ty.Forall.context != null);

    const ctx = ty.Forall.context.?;
    try std.testing.expectEqual(1, ctx.constraints.len);
    try std.testing.expectEqualStrings("Monad", ctx.constraints[0].class_name);

    // Inner type: m a -> m a
    const inner = ty.Forall.type.*;
    try std.testing.expect(inner == .Fun);
    try std.testing.expectEqual(2, inner.Fun.len);
}

test "type: constraint with type application" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const ty = try parseTestType(arena.allocator(), "foo :: Functor f => f a -> b");
    try std.testing.expect(ty == .Forall);
    try std.testing.expect(ty.Forall.context != null);
    const ctx = ty.Forall.context.?;
    try std.testing.expectEqual(1, ctx.constraints.len);
    try std.testing.expectEqualStrings("Functor", ctx.constraints[0].class_name);
    // Constraint is "Functor f", so types[0] is a type variable
    try std.testing.expect(ctx.constraints[0].types[0] == .Var);
    try std.testing.expectEqualStrings("f", ctx.constraints[0].types[0].Var);
    // The main type is a function type: f a -> b
    try std.testing.expect(ty.Forall.type.* == .Fun);
}

// ── Expression tests (Issue #30) ───────────────────────────────────────────

test "expr: lambda with single parameter" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = \\y -> y + 1");
    try std.testing.expect(expr == .Lambda);
    try std.testing.expectEqual(1, expr.Lambda.patterns.len);
    try std.testing.expectEqualStrings("y", expr.Lambda.patterns[0].Var.name);
    try std.testing.expect(expr.Lambda.body.* == .InfixApp);
}

test "expr: lambda with multiple parameters" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = \\a b c -> a + b + c");
    try std.testing.expect(expr == .Lambda);
    try std.testing.expectEqual(3, expr.Lambda.patterns.len);
    try std.testing.expectEqualStrings("a", expr.Lambda.patterns[0].Var.name);
    try std.testing.expectEqualStrings("b", expr.Lambda.patterns[1].Var.name);
    try std.testing.expectEqualStrings("c", expr.Lambda.patterns[2].Var.name);
}

test "expr: if then else" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = if True then 1 else 0");
    try std.testing.expect(expr == .If);
    try std.testing.expect(expr.If.condition.* == .Var);
    try std.testing.expect(expr.If.then_expr.* == .Lit);
    try std.testing.expect(expr.If.else_expr.* == .Lit);
}

test "expr: do notation with binding" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = do { y <- action; return y }");
    try std.testing.expect(expr == .Do);
    try std.testing.expectEqual(2, expr.Do.len);
    try std.testing.expect(expr.Do[0] == .Generator);
    const gen_pat = expr.Do[0].Generator.pat;
    try std.testing.expect(gen_pat == .Var);
    try std.testing.expectEqualStrings("y", gen_pat.Var.name);
}

test "expr: list comprehension with let qualifier" {
    // Regression test for #734: the `let` qualifier inside a list comprehension
    // must layout correctly even though it sits inside `[...]`.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = [y | z <- zs, let y = z * 2]");
    try std.testing.expect(expr == .ListComp);
    const quals = expr.ListComp.qualifiers;
    try std.testing.expectEqual(2, quals.len);

    // First qualifier: generator `z <- zs`.
    try std.testing.expect(quals[0] == .Generator);
    try std.testing.expect(quals[0].Generator.pat == .Var);
    try std.testing.expectEqualStrings("z", quals[0].Generator.pat.Var.name);

    // Second qualifier: `let y = z * 2`, holding a single binding.
    try std.testing.expect(quals[1] == .LetQualifier);
    try std.testing.expectEqual(1, quals[1].LetQualifier.len);
}

test "expr: tuple expression" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = (1, 2, 3)");
    try std.testing.expect(expr == .Tuple);
    try std.testing.expectEqual(3, expr.Tuple.len);
}

test "expr: tuple with trailing comma" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = (1, 2, )");
    try std.testing.expect(expr == .Tuple);
    try std.testing.expectEqual(2, expr.Tuple.len);
}

test "expr: list literal" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = [1, 2, 3]");
    try std.testing.expect(expr == .List);
    try std.testing.expectEqual(3, expr.List.len);
}

test "expr: empty list" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = []");
    try std.testing.expect(expr == .List);
    try std.testing.expectEqual(0, expr.List.len);
}

test "expr: list with trailing comma" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = [1, 2, 3, ]");
    try std.testing.expect(expr == .List);
    try std.testing.expectEqual(3, expr.List.len);
}

test "expr: list single element" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = [42]");
    try std.testing.expect(expr == .List);
    try std.testing.expectEqual(1, expr.List.len);
    try std.testing.expect(expr.List[0] == .Lit);
    try std.testing.expect(expr.List[0].Lit.Int.value == 42);
}

test "expr: list with string literals" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = [\"a\", \"b\", \"c\"]");
    try std.testing.expect(expr == .List);
    try std.testing.expectEqual(3, expr.List.len);
    try std.testing.expect(expr.List[0] == .Lit);
    try std.testing.expectEqualStrings("a", expr.List[0].Lit.String.value);
}

test "expr: list with variables" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = [Just x, Nothing, Just y]");
    try std.testing.expect(expr == .List);
    try std.testing.expectEqual(3, expr.List.len);
}

test "expr: nested lists" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = [[1, 2], [3, 4]]");
    try std.testing.expect(expr == .List);
    try std.testing.expectEqual(2, expr.List.len);
    try std.testing.expect(expr.List[0] == .List);
    try std.testing.expectEqual(2, expr.List[0].List.len);
}

test "expr: nested lists with trailing commas" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = [[1, 2, ], [3, 4, ]]");
    try std.testing.expect(expr == .List);
    try std.testing.expectEqual(2, expr.List.len);
    try std.testing.expect(expr.List[0] == .List);
    try std.testing.expectEqual(2, expr.List[0].List.len);
}

// ── Class, Instance, Deriving, GADT tests (Issue #33) ────────────────────

/// Helper: parse a module from source text with default parser options.
fn parseTestModule(allocator: std.mem.Allocator, source: []const u8) !ast_mod.Module {
    return parseTestModuleWithOptions(allocator, source, .{});
}

fn parseTestModuleWithOptions(
    allocator: std.mem.Allocator,
    source: []const u8,
    options: Parser.ParseOptions,
) !ast_mod.Module {
    var lexer = Lexer.init(allocator, source, 1);
    var layout = LayoutProcessor.init(allocator, &lexer);
    var diags = DiagnosticCollector.init();
    layout.setDiagnostics(&diags);
    var parser = Parser.initWithOptions(allocator, &layout, &diags, options) catch |err| switch (err) {
        error.OutOfMemory => @panic("OOM in parseTestModule"),
        error.UnexpectedToken, error.UnexpectedEOF, error.InvalidSyntax => @panic("parse error in parseTestModule"),
    };
    return try parser.parseModule();
}

fn parseTestModuleFails(allocator: std.mem.Allocator, source: []const u8) !void {
    var lexer = Lexer.init(allocator, source, 1);
    var layout = LayoutProcessor.init(allocator, &lexer);
    var diags = DiagnosticCollector.init();
    layout.setDiagnostics(&diags);
    var parser = try Parser.init(allocator, &layout, &diags);

    _ = parser.parseModule() catch {};

    if (!diags.hasErrors()) return error.ExpectedFailure;
}

test "module: empty module body at EOF" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator, "module M where");
    try std.testing.expectEqualStrings("M", mod.module_name);
    try std.testing.expectEqual(@as(usize, 0), mod.imports.len);
    try std.testing.expectEqual(@as(usize, 0), mod.declarations.len);
}

test "module: empty module body with export list and LANGUAGE pragma" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\module Prelude () where
    );
    try std.testing.expectEqualStrings("Prelude", mod.module_name);
    try std.testing.expect(mod.exports != null);
    try std.testing.expectEqual(@as(usize, 0), mod.exports.?.len);
    try std.testing.expect(mod.language_extensions.contains(.NoImplicitPrelude));
    try std.testing.expectEqual(@as(usize, 0), mod.imports.len);
    try std.testing.expectEqual(@as(usize, 0), mod.declarations.len);
}

test "module: empty module body with explicit braces" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator, "module M where {}");
    try std.testing.expectEqualStrings("M", mod.module_name);
    try std.testing.expectEqual(@as(usize, 0), mod.imports.len);
    try std.testing.expectEqual(@as(usize, 0), mod.declarations.len);
}

test "decl: class declaration without context" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\class Eq a where
        \\  (==) :: a -> a -> Bool
    );
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .Class);

    const class_decl = mod.declarations[0].Class;
    try std.testing.expectEqualStrings("Eq", class_decl.class_name);
    try std.testing.expectEqual(1, class_decl.tyvars.len);
    try std.testing.expectEqualStrings("a", class_decl.tyvars[0]);
    try std.testing.expectEqual(1, class_decl.methods.len);
    try std.testing.expectEqualStrings("==", class_decl.methods[0].name);
    try std.testing.expect(class_decl.context == null);
}

test "decl: class declaration with context" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\class (Eq a) => Ord a where
        \\  (<) :: a -> a -> Bool
    );
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .Class);

    const class_decl = mod.declarations[0].Class;
    try std.testing.expectEqualStrings("Ord", class_decl.class_name);
    try std.testing.expectEqual(1, class_decl.tyvars.len);
    try std.testing.expect(class_decl.context != null);

    const ctx = class_decl.context.?;
    try std.testing.expectEqual(1, ctx.constraints.len);
    try std.testing.expectEqualStrings("Eq", ctx.constraints[0].class_name);
    try std.testing.expectEqual(1, ctx.constraints[0].types.len);
}

test "decl: class with default implementation" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    // Default implementations are separate equations in the class body,
    // not inlined after the type signature.
    const mod = try parseTestModule(allocator,
        \\module M where
        \\class Container f where
        \\  toList :: f a -> [a]
        \\  size :: f a -> Int
        \\  size c = length (toList c)
    );
    try std.testing.expectEqual(1, mod.declarations.len);

    const class_decl = mod.declarations[0].Class;
    try std.testing.expectEqual(2, class_decl.methods.len);
    try std.testing.expectEqualStrings("toList", class_decl.methods[0].name);
    try std.testing.expect(class_decl.methods[0].default_implementation == null);
    try std.testing.expectEqualStrings("size", class_decl.methods[1].name);
    try std.testing.expect(class_decl.methods[1].default_implementation != null);
    const impls = class_decl.methods[1].default_implementation.?;
    try std.testing.expectEqual(1, impls.len);
    const impl = impls[0];
    try std.testing.expectEqual(1, impl.patterns.len); // pattern: c
    try std.testing.expect(impl.rhs == .UnGuarded);
}

test "decl: instance declaration" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    // Note: Using a simple helper for now since operator LHS parsing (== patterns = expr)
    // is not yet implemented in parseValueDecl
    const mod = try parseTestModule(allocator,
        \\module M where
        \\instance Eq Bool where
        \\  eqTrue True = True
        \\  eqFalse False = True
        \\  eqFalse _ = False
    );
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .Instance);

    const inst_decl = mod.declarations[0].Instance;
    try std.testing.expect(inst_decl.context == null);
    // After merging, `eqFalse` (2 equations) is folded into one FunBinding.
    try std.testing.expectEqual(2, inst_decl.bindings.len);
    // `eqFalse` has two equations: `False = True` and `_ = False`.
    const eq_false = inst_decl.bindings[1];
    try std.testing.expectEqualStrings("eqFalse", eq_false.name);
    try std.testing.expectEqual(2, eq_false.equations.len);
}

test "decl: instance with context" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\instance (Eq a) => Eq [a] where
        \\  [] == [] = True
    );
    try std.testing.expectEqual(1, mod.declarations.len);

    const inst_decl = mod.declarations[0].Instance;
    try std.testing.expect(inst_decl.context != null);
    const ctx = inst_decl.context.?;
    try std.testing.expectEqual(1, ctx.constraints.len);
    try std.testing.expectEqualStrings("Eq", ctx.constraints[0].class_name);
}

// ── #923: bare-context lookahead must not escape its syntactic unit ────────
//
// `lookaheadBareContext` scans forward from a conid for `=>`.  Two defects let
// it run past the unit a constraint can occupy: the balanced-group skips
// double-advanced (swallowing the following token), and unbalanced closers
// were not treated as terminators.  Both made a `=>` belonging to a *later*
// declaration, or to an *outer* context, capture an unrelated conid.

test "decl: constructor with two parenthesised fields, then a constrained signature" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    // The `=>` on the *signature* line must not make the field list of `Node`
    // look like a class context.  Before the fix the balanced-paren skip
    // stepped over the declaration-separating `v_semi`, so the scan reached
    // that `=>` and the whole `data` declaration failed to parse.
    const mod = try parseTestModule(allocator,
        \\module M where
        \\data Tree a = Leaf | Node (Tree a) a (Tree a)
        \\ins :: Ord a => a -> Tree a -> Tree a
        \\ins x Leaf = Node Leaf x Leaf
    );

    try std.testing.expect(mod.declarations[0] == .Data);
    const data_decl = mod.declarations[0].Data;
    try std.testing.expectEqualStrings("Tree", data_decl.name);
    try std.testing.expectEqual(2, data_decl.constructors.len);
    try std.testing.expectEqualStrings("Leaf", data_decl.constructors[0].name);
    try std.testing.expectEqualStrings("Node", data_decl.constructors[1].name);
    try std.testing.expectEqual(3, data_decl.constructors[1].fields.len);
}

test "decl: class head whose constraint takes a parenthesised argument" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    // `Monad (m a) =>` is the example in `lookaheadBareContext`'s own comment.
    // The double advance skipped the `=>` itself, so the context went
    // unrecognised and the head failed to parse.
    const mod = try parseTestModule(allocator,
        \\module M where
        \\class Monad (m a) => Foo m a where
        \\  foo :: m a -> Int
    );

    const class_decl = mod.declarations[0].Class;
    try std.testing.expectEqualStrings("Foo", class_decl.class_name);
    const ctx = class_decl.context.?;
    try std.testing.expectEqual(1, ctx.constraints.len);
    try std.testing.expectEqualStrings("Monad", ctx.constraints[0].class_name);
    try std.testing.expectEqual(1, ctx.constraints[0].types.len);
}

test "decl: bare instance context whose constraint takes a parenthesised argument" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    // Parsing the inner `(Maybe a)` re-enters the type parser at `Maybe`.  That
    // nested scan must stop at the unbalanced `)` rather than reaching the
    // outer `=>` and mistaking `Maybe a` for a context of its own.
    const mod = try parseTestModule(allocator,
        \\module M where
        \\instance Foo (Maybe a) => Foo [a] where
        \\  foo x = 0
    );

    const inst_decl = mod.declarations[0].Instance;
    const ctx = inst_decl.context.?;
    try std.testing.expectEqual(1, ctx.constraints.len);
    try std.testing.expectEqualStrings("Foo", ctx.constraints[0].class_name);
    try std.testing.expectEqual(1, ctx.constraints[0].types.len);
}

test "type: tuple type whose first component is a constructor application" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    // The tuple's closing paren terminates the scan: `Maybe a` here is a type,
    // not a constraint, even though a `=>` follows later in the module.
    const mod = try parseTestModule(allocator,
        \\module M where
        \\f :: (Maybe a, Int) -> Int
        \\g :: Ord a => a -> Int
    );

    try std.testing.expect(mod.declarations[0] == .TypeSig);
    try std.testing.expect(mod.declarations[0].TypeSig.type == .Fun);
}

test "decl: deriving clause with single class" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator, "module M where data Maybe a = Nothing | Just a deriving Show");
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .Data);

    const data_decl = mod.declarations[0].Data;
    try std.testing.expectEqualStrings("Maybe", data_decl.name);
    try std.testing.expectEqual(1, data_decl.tyvars.len);
    try std.testing.expectEqual(2, data_decl.constructors.len);
    try std.testing.expectEqual(1, data_decl.deriving.len);
    try std.testing.expectEqualStrings("Show", data_decl.deriving[0]);
}

test "decl: deriving clause with multiple classes" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator, "module M where data X = X deriving (Eq, Show, Ord)");
    try std.testing.expectEqual(1, mod.declarations.len);

    const data_decl = mod.declarations[0].Data;
    try std.testing.expectEqual(3, data_decl.deriving.len);
    try std.testing.expectEqualStrings("Eq", data_decl.deriving[0]);
    try std.testing.expectEqualStrings("Show", data_decl.deriving[1]);
    try std.testing.expectEqualStrings("Ord", data_decl.deriving[2]);
}

test "decl: GADT-style data declaration" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\data Expr a where
        \\  Lit :: Int -> Expr Int
        \\  Add :: Expr Int -> Expr Int -> Expr Int
    );
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .Data);

    const data_decl = mod.declarations[0].Data;
    try std.testing.expectEqualStrings("Expr", data_decl.name);
    try std.testing.expectEqual(1, data_decl.tyvars.len);
    try std.testing.expectEqualStrings("a", data_decl.tyvars[0]);
    try std.testing.expectEqual(2, data_decl.constructors.len);

    // Check GADT constructors
    try std.testing.expectEqualStrings("Lit", data_decl.constructors[0].name);
    try std.testing.expect(data_decl.constructors[0].gadt_type != null);
    try std.testing.expect(data_decl.constructors[1].gadt_type != null);
}

test "decl: newtype with deriving" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator, "module M where newtype Age = Age Int deriving (Eq, Show)");
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .Newtype);

    const newtype_decl = mod.declarations[0].Newtype;
    try std.testing.expectEqualStrings("Age", newtype_decl.name);
    try std.testing.expectEqual(0, newtype_decl.tyvars.len);
    try std.testing.expect(newtype_decl.constructor.fields[0].Plain == .Con);
    try std.testing.expectEqualStrings("Int", newtype_decl.constructor.fields[0].Plain.Con.name);
    try std.testing.expectEqual(2, newtype_decl.deriving.len);
}

test "decl: newtype fails with 0 fields" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    try parseTestModuleFails(allocator, "module M where newtype Age = Age");
}

test "decl: newtype fails with 2 fields" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    try parseTestModuleFails(allocator, "module M where newtype Age = Age Int String");
}

test "decl: multiple declarations in module" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    // Using single-line explicit-brace syntax to test multiple declarations
    const mod = try parseTestModule(allocator,
        \\module M where
        \\class Eq a where { (==) :: a -> a -> Bool }
        \\data Bool = True | False deriving Eq
        \\instance Eq Bool where { eqBool _ = False }
    );
    try std.testing.expectEqual(3, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .Class);
    try std.testing.expect(mod.declarations[1] == .Data);
    try std.testing.expect(mod.declarations[2] == .Instance);
}

test "decl: operator type signature (varsym)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\(|>) :: a -> (a -> b) -> b
    );
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .TypeSig);
    const sig = mod.declarations[0].TypeSig;
    try std.testing.expectEqual(1, sig.names.len);
    try std.testing.expectEqualStrings("|>", sig.names[0]);
}

test "decl: operator type signature (consym)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\(+++) :: String -> String -> String
    );
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .TypeSig);
    const sig = mod.declarations[0].TypeSig;
    try std.testing.expectEqual(1, sig.names.len);
    try std.testing.expectEqualStrings("+++", sig.names[0]);
}

test "decl: operator function definition (varsym prefix form)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\(|>) x f = f x
    );
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .FunBind);
    const bind = mod.declarations[0].FunBind;
    try std.testing.expectEqualStrings("|>", bind.name);
    try std.testing.expectEqual(2, bind.equations[0].patterns.len);
}

test "decl: operator function definition (infix style)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    // x |> f = f x  — infix funlhs: pat1 op pat2
    const mod = try parseTestModule(allocator,
        \\module M where
        \\x |> f = f x
    );
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .FunBind);
    const bind = mod.declarations[0].FunBind;
    try std.testing.expectEqualStrings("|>", bind.name);
    // lhs pat (x) + rhs pat (f) = 2 patterns
    try std.testing.expectEqual(2, bind.equations[0].patterns.len);
}

test "decl: operator export in export list (consym)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M ((+++)) where
        \\(+++) x y = x
    );
    try std.testing.expect(mod.exports != null);
    try std.testing.expectEqual(1, mod.exports.?.len);
    try std.testing.expect(mod.exports.?[0] == .Var);
    try std.testing.expectEqualStrings("+++", mod.exports.?[0].Var);
}

test "decl: where clause after do block" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\f = do
        \\    g
        \\    h
        \\  where
        \\    g = return ()
        \\    h = return ()
    );
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .FunBind);
    const bind = mod.declarations[0].FunBind;
    try std.testing.expect(bind.equations[0].where_clause != null);
    try std.testing.expectEqual(2, bind.equations[0].where_clause.?.len);
}

test "decl: multiline type signature" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    // Type sig where name and :: are on different lines (Haskell 2010 §4.4.1)
    const mod = try parseTestModule(allocator,
        \\module M where
        \\multilineSig
        \\    :: Int
        \\    -> String
        \\    -> Bool
        \\multilineSig _ _ = True
    );
    try std.testing.expectEqual(2, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .TypeSig);
    try std.testing.expect(mod.declarations[1] == .FunBind);
}

test "decl: multiline function application in rhs" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\longApp = foldr
        \\    (+)
        \\    0
        \\    [1,2,3]
    );
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .FunBind);
}

// ── Operator section tests (Issue #202) ──────────────────────────────────

test "expr: left section with consym operator (p ++)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const expr = try parseTestExpr(&arena, "f p = map (p ++) xs");
    // map (p ++) xs → App(App(map, LeftSection(p, ++)), xs)
    try std.testing.expect(expr == .App);
    const inner = expr.App.fn_expr.*;
    try std.testing.expect(inner == .App);
    const section = inner.App.arg_expr.*;
    try std.testing.expect(section == .LeftSection);
    try std.testing.expectEqualStrings("p", section.LeftSection.expr.*.Var.name);
    try std.testing.expectEqualStrings("++", section.LeftSection.op.name);
}

test "expr: left section with cons operator (0 :)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const expr = try parseTestExpr(&arena, "f = (0 :)");
    try std.testing.expect(expr == .LeftSection);
    try std.testing.expect(expr.LeftSection.expr.* == .Lit);
    try std.testing.expectEqualStrings(":", expr.LeftSection.op.name);
}

test "expr: left section with minus operator (10 -)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const expr = try parseTestExpr(&arena, "f = (10 -)");
    try std.testing.expect(expr == .LeftSection);
    try std.testing.expect(expr.LeftSection.expr.* == .Lit);
    try std.testing.expectEqualStrings("-", expr.LeftSection.op.name);
}

test "expr: case expression with multiple alternatives" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const expr = try parseTestExpr(&arena,
        \\f x = case x of
        \\    Nothing -> 0
        \\    Just y  -> y
    );
    try std.testing.expect(expr == .Case);
    try std.testing.expectEqual(2, expr.Case.alts.len);
}

test "expr: left section with string consym (\"Hello, \" ++)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const expr = try parseTestExpr(&arena,
        \\f = ("Hello, " ++)
    );
    try std.testing.expect(expr == .LeftSection);
    try std.testing.expect(expr.LeftSection.expr.* == .Lit);
    try std.testing.expectEqualStrings("++", expr.LeftSection.op.name);
}

// Issue #218: backtick left sections with compound LHS
test "expr: backtick left section with compound LHS (x + y `div`)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const expr = try parseTestExpr(&arena,
        \\f = (x + y `div`)
    );
    try std.testing.expect(expr == .LeftSection);
    // The LHS should be an InfixApp (x + y)
    try std.testing.expect(expr.LeftSection.expr.* == .InfixApp);
    try std.testing.expectEqualStrings("div", expr.LeftSection.op.name);
}

test "expr: right section with consym (++ \"!\")" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const expr = try parseTestExpr(&arena,
        \\f = (++ "!")
    );
    try std.testing.expect(expr == .RightSection);
    try std.testing.expectEqualStrings("++", expr.RightSection.op.name);
    try std.testing.expect(expr.RightSection.expr.* == .Lit);
}

test "module: sc009 lambda — case alts, sections, and list types" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    const mod = try parseTestModule(allocator,
        \\module Sc009Lambda where
        \\double :: Int -> Int
        \\double = \x -> x * 2
        \\mapMaybe :: (a -> b) -> Maybe a -> Maybe b
        \\mapMaybe f = \m -> case m of
        \\    Nothing -> Nothing
        \\    Just x  -> Just (f x)
        \\increment :: [Int] -> [Int]
        \\increment = map (+ 1)
        \\prefix :: String -> [String] -> [String]
        \\prefix p = map (p ++)
    );
    try std.testing.expectEqual(8, mod.declarations.len);
}

test "module: sc033 sections — consym, minus, backtick left sections" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    const mod = try parseTestModule(allocator,
        \\module Sc033SectionsOperators where
        \\appendBang :: [String] -> [String]
        \\appendBang = map (++ "!")
        \\subtractFrom10 :: [Int] -> [Int]
        \\subtractFrom10 = map (10 -)
        \\divides :: Int -> Int -> Bool
        \\n `divides` m = m `mod` n == 0
        \\prependZero :: [Int] -> [Int]
        \\prependZero = (0 :)
        \\greet :: String -> String
        \\greet = ("Hello, " ++)
    );
    try std.testing.expectEqual(10, mod.declarations.len);
}

test "decl: H98 existential data constructor" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\data ShowBox = forall a. Show a => MkShowBox a
    );
    try std.testing.expectEqual(1, mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .Data);

    const data_decl = mod.declarations[0].Data;
    try std.testing.expectEqualStrings("ShowBox", data_decl.name);
    try std.testing.expectEqual(0, data_decl.tyvars.len);
    try std.testing.expectEqual(1, data_decl.constructors.len);

    const con = data_decl.constructors[0];
    try std.testing.expectEqualStrings("MkShowBox", con.name);
    try std.testing.expectEqual(1, con.ex_tyvars.len);
    try std.testing.expectEqualStrings("a", con.ex_tyvars[0]);
    try std.testing.expect(con.ex_context != null);
    try std.testing.expectEqual(1, con.ex_context.?.constraints.len);
    try std.testing.expectEqualStrings("Show", con.ex_context.?.constraints[0].class_name);
    try std.testing.expectEqual(1, con.fields.len);
}

test "decl: GADT constructor with constraint" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\data Expr a where
        \\  Eq :: Eq a => Expr a -> Expr a -> Expr Bool
        \\  If :: Expr Bool -> Expr a -> Expr a -> Expr a
    );
    try std.testing.expectEqual(1, mod.declarations.len);

    const data_decl = mod.declarations[0].Data;
    try std.testing.expectEqual(2, data_decl.constructors.len);
    try std.testing.expectEqualStrings("Eq", data_decl.constructors[0].name);
    try std.testing.expect(data_decl.constructors[0].gadt_type != null);
    try std.testing.expect(data_decl.constructors[1].gadt_type != null);
}

test "decl: GADT with existential via constraint" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\data Showable where
        \\  MkShowable :: Show a => a -> Showable
    );
    try std.testing.expectEqual(1, mod.declarations.len);

    const data_decl = mod.declarations[0].Data;
    try std.testing.expectEqual(1, data_decl.constructors.len);
    try std.testing.expectEqualStrings("MkShowable", data_decl.constructors[0].name);
    try std.testing.expect(data_decl.constructors[0].gadt_type != null);
}

test "decl: sc015 forall types file constructs" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    // Simple forall type signature
    const mod1 = try parseTestModule(allocator,
        \\module M where
        \\identity :: forall a. a -> a
        \\identity x = x
    );
    try std.testing.expectEqual(2, mod1.declarations.len);

    // Forall with constraint
    const mod2 = try parseTestModule(allocator,
        \\module M where
        \\showAndReturn :: forall a. Show a => a -> String
        \\showAndReturn x = show x
    );
    try std.testing.expectEqual(2, mod2.declarations.len);

    // Multiple constraints in type sig
    const mod3 = try parseTestModule(allocator,
        \\module M where
        \\bothConstraints :: (Show a, Eq a) => a -> a -> String
        \\bothConstraints x y = show x
    );
    try std.testing.expectEqual(2, mod3.declarations.len);

    // All sc015 constructs together (without cons patterns which are a separate issue)
    const mod4 = try parseTestModule(allocator,
        \\module M where
        \\identity :: forall a. a -> a
        \\identity x = x
        \\showAndReturn :: forall a. Show a => a -> String
        \\showAndReturn x = show x
        \\data ShowBox = forall a. Show a => MkShowBox a
        \\bothConstraints :: (Show a, Eq a) => a -> a -> String
        \\bothConstraints x y = show x
    );
    try std.testing.expectEqual(7, mod4.declarations.len);
}

test "decl: data declaration with kind-annotated type variable" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\data SafeList a (n :: Nat) where
        \\  Nil  :: SafeList a Zero
        \\  Cons :: a -> SafeList a n -> SafeList a (Succ n)
    );
    try std.testing.expectEqual(1, mod.declarations.len);

    const data_decl = mod.declarations[0].Data;
    try std.testing.expectEqualStrings("SafeList", data_decl.name);
    try std.testing.expectEqual(2, data_decl.tyvars.len);
    try std.testing.expectEqualStrings("a", data_decl.tyvars[0]);
    try std.testing.expectEqualStrings("n", data_decl.tyvars[1]);
    try std.testing.expectEqual(2, data_decl.constructors.len);
}

test "decl: bang pattern on function argument" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const decls = (try parseTestModule(arena.allocator(),
        \\module Test where
        \\f !x = x
    )).declarations;
    try std.testing.expect(decls.len == 1);
    const decl = decls[0];
    try std.testing.expect(decl == .FunBind);
    try std.testing.expectEqualStrings("f", decl.FunBind.name);
    try std.testing.expect(decl.FunBind.equations[0].patterns[0] == .Bang);
    try std.testing.expect(decl.FunBind.equations[0].patterns[0].Bang.pat.* == .Var);
}

test "decl: bang pattern in pattern binding" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const decls = (try parseTestModule(arena.allocator(),
        \\module Test where
        \\!x = 42
    )).declarations;
    try std.testing.expect(decls.len == 1);
    const decl = decls[0];
    try std.testing.expect(decl == .PatBind);
    try std.testing.expect(decl.PatBind.pattern == .Bang);
}

// ============================================================================
// Field Selector Tests (Issue #139)
// ============================================================================
//
// In Haskell 2010, field selectors are just variables that happen to be
// field names from record types. The parser treats them as regular Var
// expressions. The distinction between a field selector and a regular
// variable is determined by the typechecker based on record type info.
//
// For example, in:
//   data Point = Point { x :: Int, y :: Int }
//   getX = x       -- x is a field selector of type Point -> Int
//   getX p = x p   -- x applied to p, also a field selector
//
// The parser doesn't need to know that 'x' is a field name - it just
// parses it as a variable. The typechecker resolves the actual type.

test "field selector: variable as field selector" {
    // Field selector used as a function (e.g., getMaxRetry = maxRetry)
    // The parser treats 'maxRetry' as a regular variable.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const rhs = try parseTestExpr(&arena, "getMaxRetry = maxRetry");

    // RHS should be a Var expression
    try std.testing.expect(rhs == .Var);
    try std.testing.expectEqualStrings("maxRetry", rhs.Var.name);
}

test "field selector: field selector application" {
    // Field selector applied to argument (e.g., x p)
    // Parses as App(Var("x"), Var("p"))
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const rhs = try parseTestExpr(&arena, "getX p = x p");

    // RHS should be App(Var("x"), Var("p"))
    try std.testing.expect(rhs == .App);
    try std.testing.expect(rhs.App.fn_expr.* == .Var);
    try std.testing.expectEqualStrings("x", rhs.App.fn_expr.Var.name);
    try std.testing.expect(rhs.App.arg_expr.* == .Var);
    try std.testing.expectEqualStrings("p", rhs.App.arg_expr.Var.name);
}

test "field selector: chained field selector application" {
    // Multiple field selectors in an expression (e.g., x p + y p)
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const rhs = try parseTestExpr(&arena, "sum p = x p + y p");

    // Should parse as InfixApp(App(x, p), +, App(y, p))
    try std.testing.expect(rhs == .InfixApp);
    try std.testing.expectEqualStrings("+", rhs.InfixApp.op.name);

    // Left side: App(x, p)
    try std.testing.expect(rhs.InfixApp.left.* == .App);
    try std.testing.expectEqualStrings("x", rhs.InfixApp.left.App.fn_expr.Var.name);

    // Right side: App(y, p)
    try std.testing.expect(rhs.InfixApp.right.* == .App);
    try std.testing.expectEqualStrings("y", rhs.InfixApp.right.App.fn_expr.Var.name);
}

test "record: construction with field punning" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\data Point = Point { x :: Int, y :: Int }
        \\origin = Point { x = 0, y = 0 }
    );
    try std.testing.expectEqual(2, mod.declarations.len);

    // Second declaration is the origin binding
    const origin_decl = mod.declarations[1];
    try std.testing.expect(origin_decl == .FunBind);
    const rhs = origin_decl.FunBind.equations[0].rhs.UnGuarded;

    // Should be RecordCon
    try std.testing.expect(rhs == .RecordCon);
    try std.testing.expectEqualStrings("Point", rhs.RecordCon.con.name);
    try std.testing.expectEqual(@as(usize, 2), rhs.RecordCon.fields.len);
}

test "record: update syntax" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\data Config = Config { verbose :: Bool }
        \\setVerbose cfg = cfg { verbose = True }
    );
    try std.testing.expectEqual(2, mod.declarations.len);

    // Second declaration is setVerbose
    const fn_decl = mod.declarations[1];
    try std.testing.expect(fn_decl == .FunBind);
    const rhs = fn_decl.FunBind.equations[0].rhs.UnGuarded;

    // Should be RecordUpdate
    try std.testing.expect(rhs == .RecordUpdate);
    try std.testing.expect(rhs.RecordUpdate.expr.* == .Var);
    try std.testing.expectEqual(@as(usize, 1), rhs.RecordUpdate.fields.len);
    try std.testing.expectEqualStrings("verbose", rhs.RecordUpdate.fields[0].field_name);
}

test "record: nested field selector in update" {
    // Complex case: app { config = (config app) { verbose = True } }
    // The inner 'config app' is field selector application
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\data App = App { config :: Config }
        \\setVerbose app = app { config = config app }
    );
    try std.testing.expectEqual(2, mod.declarations.len);

    const fn_decl = mod.declarations[1];
    try std.testing.expect(fn_decl == .FunBind);
    const rhs = fn_decl.FunBind.equations[0].rhs.UnGuarded;

    // Outer should be RecordUpdate
    try std.testing.expect(rhs == .RecordUpdate);

    // The field value should be App(Var("config"), Var("app"))
    const field_val = rhs.RecordUpdate.fields[0].expr;
    try std.testing.expect(field_val == .App);
    try std.testing.expectEqualStrings("config", field_val.App.fn_expr.Var.name);
    try std.testing.expectEqualStrings("app", field_val.App.arg_expr.Var.name);
}

test "record: pattern with field punning" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\getX Point { x = n } = n
    );
    try std.testing.expectEqual(1, mod.declarations.len);

    const fn_decl = mod.declarations[0];
    try std.testing.expect(fn_decl == .FunBind);

    // First pattern should be RecPat
    const pat = fn_decl.FunBind.equations[0].patterns[0];
    try std.testing.expect(pat == .RecPat);
    try std.testing.expectEqualStrings("Point", pat.RecPat.con.name);
    try std.testing.expectEqual(@as(usize, 1), pat.RecPat.fields.len);
    try std.testing.expectEqualStrings("x", pat.RecPat.fields[0].field_name);
}

// ── LANGUAGE Pragma Tests ────────────────────────────────────────────────────

const LangPragmaTestResult = struct {
    module: ast_mod.Module,
    diags: DiagnosticCollector,
};

/// Parse a test module while exposing the collector so tests can assert on the
/// structured diagnostics emitted by LANGUAGE pragmas. Callers pass an arena
/// allocator; parser and layout state is intentionally left to arena cleanup.
fn parseTestModuleWithDiags(allocator: std.mem.Allocator, source: []const u8) !LangPragmaTestResult {
    var lexer = Lexer.init(allocator, source, 1);
    var layout = LayoutProcessor.init(allocator, &lexer);
    var diags = DiagnosticCollector.init();
    layout.setDiagnostics(&diags);
    var parser = Parser.init(allocator, &layout, &diags) catch |err| switch (err) {
        error.OutOfMemory => @panic("OOM in parseTestModuleWithDiags"),
        error.UnexpectedToken, error.UnexpectedEOF, error.InvalidSyntax => @panic("parse error in parseTestModuleWithDiags"),
    };
    const module = try parser.parseModule();
    return .{ .module = module, .diags = diags };
}

test "parseLangPragma: known extension populates EnumSet" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    // Pragmas before imports (implicit Main module, like VTT test)
    const mod = try parseTestModule(allocator,
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\
        \\x = 1
    );
    try std.testing.expect(mod.language_extensions.contains(.NoImplicitPrelude));
    try std.testing.expect(!mod.language_extensions.contains(.TypeApplications));
}

test "parseLangPragma: multiple extensions in one pragma" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\{-# LANGUAGE NoImplicitPrelude, TypeApplications #-}
        \\
        \\x = 1
    );
    try std.testing.expect(mod.language_extensions.contains(.NoImplicitPrelude));
    try std.testing.expect(mod.language_extensions.contains(.TypeApplications));
}

test "parseLangPragma: multiple pragmas accumulate" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\{-# LANGUAGE TypeApplications #-}
        \\
        \\x = 1
    );
    try std.testing.expect(mod.language_extensions.contains(.NoImplicitPrelude));
    try std.testing.expect(mod.language_extensions.contains(.TypeApplications));
}

test "parseLangPragma: no pragmas yields empty EnumSet" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\x = 1
    );
    try std.testing.expectEqual(@as(usize, 0), mod.language_extensions.count());
}

test "ParseOptions: default extensions seed module language_extensions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    var defaults = std.EnumSet(ast_mod.LanguageExtension).initEmpty();
    defaults.insert(.NoImplicitPrelude);
    defaults.insert(.TypeApplications);
    const mod = try parseTestModuleWithOptions(allocator,
        \\module M where
        \\x = 1
    , .{ .default_extensions = defaults });
    try std.testing.expect(mod.language_extensions.contains(.NoImplicitPrelude));
    try std.testing.expect(mod.language_extensions.contains(.TypeApplications));
    try std.testing.expect(!mod.language_extensions.contains(.OverloadedStrings));
}

test "ParseOptions: default extensions union with LANGUAGE pragmas" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    var defaults = std.EnumSet(ast_mod.LanguageExtension).initEmpty();
    defaults.insert(.NoImplicitPrelude);
    const mod = try parseTestModuleWithOptions(allocator,
        \\{-# LANGUAGE TypeApplications #-}
        \\module M where
        \\x = 1
    , .{ .default_extensions = defaults });
    try std.testing.expect(mod.language_extensions.contains(.NoImplicitPrelude));
    try std.testing.expect(mod.language_extensions.contains(.TypeApplications));
}

test "ParseOptions: default NoImplicitPrelude recorded without pragma" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    var defaults = std.EnumSet(ast_mod.LanguageExtension).initEmpty();
    defaults.insert(.NoImplicitPrelude);
    const mod = try parseTestModuleWithOptions(allocator,
        \\module M where
        \\x = 1
    , .{ .default_extensions = defaults });
    try std.testing.expect(mod.language_extensions.contains(.NoImplicitPrelude));
    try std.testing.expectEqual(@as(usize, 1), mod.language_extensions.count());
}

test "parseLangPragma: CPP emits structured error at extension token" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const result = try parseTestModuleWithDiags(arena.allocator(),
        "{-# LANGUAGE CPP #-}\nx = 1\n",
    );

    try std.testing.expectEqual(@as(usize, 1), result.module.declarations.len);
    try std.testing.expectEqual(@as(usize, 0), result.module.language_extensions.count());
    try std.testing.expect(result.diags.hasErrors());
    try std.testing.expectEqual(@as(usize, 1), result.diags.diagnostics.items.len);

    const diag = result.diags.diagnostics.items[0];
    try std.testing.expectEqual(diag_mod.Severity.@"error", diag.severity);
    try std.testing.expectEqual(diag_mod.DiagnosticCode.parse_error, diag.code);
    try std.testing.expectEqualStrings(
        "CPP preprocessing is not supported: rhc does not run a C preprocessor",
        diag.message,
    );
    try std.testing.expectEqual(@as(u32, 1), diag.span.start.file_id);
    try std.testing.expectEqual(@as(u32, 1), diag.span.start.line);
    try std.testing.expectEqual(@as(u32, 14), diag.span.start.column);
    try std.testing.expectEqual(@as(u32, 1), diag.span.end.line);
    try std.testing.expectEqual(@as(u32, 17), diag.span.end.column);
}

test "parseLangPragma: CPP error continues collecting extensions and warnings" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const result = try parseTestModuleWithDiags(arena.allocator(),
        "{-# LANGUAGE CPP, NoImplicitPrelude, Bogus #-}\nx = 1\n",
    );

    try std.testing.expectEqual(@as(usize, 1), result.module.declarations.len);
    try std.testing.expect(result.module.language_extensions.contains(.NoImplicitPrelude));
    try std.testing.expectEqual(@as(usize, 1), result.module.language_extensions.count());
    try std.testing.expect(result.diags.hasErrors());
    try std.testing.expectEqual(@as(usize, 2), result.diags.diagnostics.items.len);

    const cpp_diag = result.diags.diagnostics.items[0];
    try std.testing.expectEqual(diag_mod.Severity.@"error", cpp_diag.severity);
    try std.testing.expectEqual(diag_mod.DiagnosticCode.parse_error, cpp_diag.code);
    try std.testing.expectEqualStrings(
        "CPP preprocessing is not supported: rhc does not run a C preprocessor",
        cpp_diag.message,
    );
    try std.testing.expectEqual(@as(u32, 1), cpp_diag.span.start.line);
    try std.testing.expectEqual(@as(u32, 14), cpp_diag.span.start.column);
    try std.testing.expectEqual(@as(u32, 17), cpp_diag.span.end.column);

    const bogus_diag = result.diags.diagnostics.items[1];
    try std.testing.expectEqual(diag_mod.Severity.warning, bogus_diag.severity);
    try std.testing.expectEqual(diag_mod.DiagnosticCode.parse_error, bogus_diag.code);
    try std.testing.expectEqualStrings("unrecognised LANGUAGE extension: Bogus", bogus_diag.message);
    try std.testing.expectEqual(@as(u32, 1), bogus_diag.span.start.line);
    try std.testing.expectEqual(@as(u32, 38), bogus_diag.span.start.column);
    try std.testing.expectEqual(@as(u32, 43), bogus_diag.span.end.column);
}

test "parseLangPragma: NoCPP remains an unrecognised extension warning" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const result = try parseTestModuleWithDiags(arena.allocator(),
        "{-# LANGUAGE NoCPP #-}\nx = 1\n",
    );

    try std.testing.expectEqual(@as(usize, 1), result.module.declarations.len);
    try std.testing.expectEqual(@as(usize, 0), result.module.language_extensions.count());
    try std.testing.expect(!result.diags.hasErrors());
    try std.testing.expectEqual(@as(usize, 1), result.diags.diagnostics.items.len);

    const diag = result.diags.diagnostics.items[0];
    try std.testing.expectEqual(diag_mod.Severity.warning, diag.severity);
    try std.testing.expectEqual(diag_mod.DiagnosticCode.parse_error, diag.code);
    try std.testing.expectEqualStrings("unrecognised LANGUAGE extension: NoCPP", diag.message);
    try std.testing.expectEqual(@as(u32, 1), diag.span.start.line);
    try std.testing.expectEqual(@as(u32, 14), diag.span.start.column);
    try std.testing.expectEqual(@as(u32, 19), diag.span.end.column);
}

// ============================================================================
// Multiple consecutive parenthesized patterns (Issue #540)
// ============================================================================

test "decl: multiple consecutive parenthesized cons patterns" {
    // Haskell 2010: zip (x:xs) (y:ys) = ... — two consecutive paren cons patterns
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\myzip (x:xs) (y:ys) = (x, y) : myzip xs ys
    );
    try std.testing.expectEqual(@as(usize, 1), mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .FunBind);
    const bind = mod.declarations[0].FunBind;
    try std.testing.expectEqualStrings("myzip", bind.name);
    try std.testing.expectEqual(@as(usize, 2), bind.equations[0].patterns.len);
    try std.testing.expect(bind.equations[0].patterns[0] == .Paren);
    try std.testing.expect(bind.equations[0].patterns[1] == .Paren);
}

test "decl: parenthesized cons pattern using contextual keyword 'as'" {
    // In Haskell 2010, 'as' is NOT a reserved word — it is a contextual keyword
    // that is only special in import declarations (§2.4). The pattern (a:as)
    // must be accepted with 'as' parsed as a variable name.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\f (a:as) x = x
    );
    try std.testing.expectEqual(@as(usize, 1), mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .FunBind);
    const bind = mod.declarations[0].FunBind;
    try std.testing.expectEqualStrings("f", bind.name);
    try std.testing.expectEqual(@as(usize, 2), bind.equations[0].patterns.len);
    try std.testing.expect(bind.equations[0].patterns[0] == .Paren);
    try std.testing.expect(bind.equations[0].patterns[1] == .Var);
}

test "decl: multiple consecutive parenthesized cons patterns with 'as'" {
    // The original failing case from issue #540: zip (a:as) (b:bs) = ...
    // Uses 'as' which is a contextual keyword, not a reserved word.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\zip (a:as) (b:bs) = (a, b) : zip as bs
    );
    try std.testing.expectEqual(@as(usize, 1), mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .FunBind);
    const bind = mod.declarations[0].FunBind;
    try std.testing.expectEqualStrings("zip", bind.name);
    try std.testing.expectEqual(@as(usize, 2), bind.equations[0].patterns.len);
    try std.testing.expect(bind.equations[0].patterns[0] == .Paren);
    try std.testing.expect(bind.equations[0].patterns[1] == .Paren);
}

test "decl: multiple consecutive parenthesized constructor patterns" {
    // f (Just x) (Just y) = (x, y) — two consecutive paren constructor patterns
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\f (Just x) (Just y) = (x, y)
    );
    try std.testing.expectEqual(@as(usize, 1), mod.declarations.len);
    try std.testing.expect(mod.declarations[0] == .FunBind);
    const bind = mod.declarations[0].FunBind;
    try std.testing.expectEqualStrings("f", bind.name);
    try std.testing.expectEqual(@as(usize, 2), bind.equations[0].patterns.len);
    try std.testing.expect(bind.equations[0].patterns[0] == .Paren);
    try std.testing.expect(bind.equations[0].patterns[1] == .Paren);
}

// ── #958: tuples whose first component is an infix application ──────
//
// The comma check after `(` runs against the *application* prefix, because
// parsing a full expression up front would swallow the operator of a left
// section `(x +)`.  A tuple whose first component contains an operator is
// therefore only recognisable once the infix expression is complete.

test "expr: tuple whose first component is an infix application" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = (1 + 2, 3)");
    try std.testing.expect(expr == .Tuple);
    try std.testing.expectEqual(2, expr.Tuple.len);
    try std.testing.expect(expr.Tuple[0] == .InfixApp);
    try std.testing.expect(expr.Tuple[1] == .Lit);
}

test "expr: tuple with infix applications in several components" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = (a == b, c, d * e)");
    try std.testing.expect(expr == .Tuple);
    try std.testing.expectEqual(3, expr.Tuple.len);
    try std.testing.expect(expr.Tuple[0] == .InfixApp);
    try std.testing.expect(expr.Tuple[1] == .Var);
    try std.testing.expect(expr.Tuple[2] == .InfixApp);
}

test "expr: tuple whose first component is a backtick application" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = (n `div` 2, n)");
    try std.testing.expect(expr == .Tuple);
    try std.testing.expectEqual(2, expr.Tuple.len);
    try std.testing.expect(expr.Tuple[0] == .InfixApp);
}

test "expr: infix-first tuple honours precedence in its components" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // (1 + 2 * 3, 4) — the first component must be 1 + (2 * 3), not (1 + 2) * 3.
    const expr = try parseTestExpr(&arena, "x = (1 + 2 * 3, 4)");
    try std.testing.expect(expr == .Tuple);
    try std.testing.expectEqual(2, expr.Tuple.len);
    const first = expr.Tuple[0];
    try std.testing.expect(first == .InfixApp);
    try std.testing.expectEqualStrings("+", first.InfixApp.op.name);
    try std.testing.expect(first.InfixApp.right.* == .InfixApp);
    try std.testing.expectEqualStrings("*", first.InfixApp.right.InfixApp.op.name);
}

test "expr: infix-first tuple tolerates a trailing comma" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = (1 + 2, )");
    try std.testing.expect(expr == .Tuple);
    try std.testing.expectEqual(1, expr.Tuple.len);
    try std.testing.expect(expr.Tuple[0] == .InfixApp);
}

test "expr: left section still parses as a section, not a tuple" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = (1 +)");
    try std.testing.expect(expr == .LeftSection);
    try std.testing.expectEqualStrings("+", expr.LeftSection.op.name);
}

test "expr: right section still parses as a section, not a tuple" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const expr = try parseTestExpr(&arena, "x = (+ 1)");
    try std.testing.expect(expr == .RightSection);
    try std.testing.expectEqualStrings("+", expr.RightSection.op.name);
}

test "import spec #823: reserved operator tokens in import lists and sublists" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\import Prelude (Num((-)), (!))
        \\import Data.Function ((.))
        \\import A (MyClass((-)))
    );
    try std.testing.expectEqual(@as(usize, 3), mod.imports.len);

    const prelude_items = mod.imports[0].specs.?.items;
    try std.testing.expectEqual(@as(usize, 2), prelude_items.len);
    try std.testing.expect(prelude_items[0] == .TyCon);
    try std.testing.expectEqualStrings("Num", prelude_items[0].TyCon.name);
    try std.testing.expectEqualStrings("-", prelude_items[0].TyCon.sub.Named[0]);
    try std.testing.expect(prelude_items[1] == .Var);
    try std.testing.expectEqualStrings("!", prelude_items[1].Var);

    const function_items = mod.imports[1].specs.?.items;
    try std.testing.expectEqual(@as(usize, 1), function_items.len);
    try std.testing.expect(function_items[0] == .Var);
    try std.testing.expectEqualStrings(".", function_items[0].Var);

    const class_items = mod.imports[2].specs.?.items;
    try std.testing.expect(class_items[0] == .TyCon);
    try std.testing.expectEqualStrings("-", class_items[0].TyCon.sub.Named[0]);
}

test "import spec #823: constructor operator import emits Con spec" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\import M ((:))
    );
    try std.testing.expectEqual(@as(usize, 1), mod.imports.len);
    const items = mod.imports[0].specs.?.items;
    try std.testing.expectEqual(@as(usize, 1), items.len);
    try std.testing.expect(items[0] == .Con);
    try std.testing.expectEqualStrings(":", items[0].Con);
}

test "import spec #823: method sublists accept varids and parenthesised operators" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    const mod = try parseTestModule(allocator,
        \\module M where
        \\import A (MyClass(myMethod, (>>=)))
        \\import B (Applicative((<*>)), Monad((>>=)))
    );
    try std.testing.expectEqual(@as(usize, 2), mod.imports.len);

    const first_items = mod.imports[0].specs.?.items;
    try std.testing.expectEqual(@as(usize, 1), first_items.len);
    try std.testing.expect(first_items[0] == .TyCon);
    try std.testing.expectEqualStrings("MyClass", first_items[0].TyCon.name);
    try std.testing.expect(first_items[0].TyCon.sub == .Named);
    const first_sub = first_items[0].TyCon.sub.Named;
    try std.testing.expectEqual(@as(usize, 2), first_sub.len);
    try std.testing.expectEqualStrings("myMethod", first_sub[0]);
    try std.testing.expectEqualStrings(">>=", first_sub[1]);

    const second_items = mod.imports[1].specs.?.items;
    try std.testing.expectEqual(@as(usize, 2), second_items.len);
    try std.testing.expect(second_items[0] == .TyCon);
    try std.testing.expectEqualStrings("Applicative", second_items[0].TyCon.name);
    try std.testing.expect(second_items[0].TyCon.sub == .Named);
    try std.testing.expectEqualStrings("<*>", second_items[0].TyCon.sub.Named[0]);
    try std.testing.expect(second_items[1] == .TyCon);
    try std.testing.expectEqualStrings("Monad", second_items[1].TyCon.name);
    try std.testing.expect(second_items[1].TyCon.sub == .Named);
    try std.testing.expectEqualStrings(">>=", second_items[1].TyCon.sub.Named[0]);
}
