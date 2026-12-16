const std = @import("std");
const lexer_mod = @import("lexer.zig");
const span_mod = @import("../diagnostics/span.zig");
const diag_mod = @import("../diagnostics/diagnostic.zig");
const Lexer = lexer_mod.Lexer;
const Token = lexer_mod.Token;
const LocatedToken = lexer_mod.LocatedToken;

/// The keyword that opened a layout context.
/// Used to correctly scope the `in` keyword: it closes exactly the innermost
/// `let` context and any implicit contexts nested inside it, but not outer
/// `where`, `do`, or `of` contexts.
///
/// Haskell 2010 §10.3 rule L5: L (in : ts) (m:ms) = } : L (in : ts) ms  if m /= 0
/// This rule closes implicit contexts one-by-one until a 0 (explicit) is found.
/// However, a well-formed program never has `in` inside `where`/`do`/`of` without
/// first having matched a `let`.  We track the opener so we stop closing at the
/// first non-`let` boundary, preventing `in` from consuming outer layout blocks.
pub const ContextKind = enum {
    /// Opened by `where`, `do`, or `of`.  Not closed by `in`.
    block,
    /// Opened by `let`.  Closed by `in`.
    let_binding,
    /// Explicit brace `{`.  Never auto-closed.
    explicit,
};

const Context = struct {
    column: usize,
    kind: ContextKind,
    // Explicit-delimiter nesting depth at the moment this context was opened.
    // Used to close contexts that began inside a `(`/`[` pair when the matching
    // `)`/`]` is reached (e.g. a `let` qualifier inside a list comprehension).
    // See `closeContextsAboveDelimiterDepth`.
    delim_depth: usize,
};

/// Implements the Haskell 2010 layout rule (Report section 2.7 and 10.3).
/// This component sits between the Lexer and the Parser.
pub const LayoutProcessor = struct {
    allocator: std.mem.Allocator,
    lexer: *Lexer,
    // Layout context stack.  Each entry records the column and the keyword that
    // opened the context.  column = 0 in an explicit context is redundant but
    // kept for clarity; use kind == .explicit to test.
    stack: std.ArrayListUnmanaged(Context),
    // Queue of tokens to be returned before pulling from the lexer.
    pending: std.ArrayListUnmanaged(LocatedToken),
    // Flag set when a layout-triggering keyword (where, let, do, of) is encountered.
    layout_pending: bool,
    // The keyword that triggered the pending layout context (so we know its kind).
    pending_kind: ContextKind,
    // Buffer for a token that needs to be re-processed.
    peeked_token: ?LocatedToken,
    // The very first token of the module.
    first_token: bool,
    // Set to true when a new context is pushed, to avoid a semicolon before the first token.
    context_just_opened: bool,
    // Track the last token's line for layout validation.
    // Helps detect dangling operators like "+ 1" that should be rejected.
    last_token_line: usize,
    // Track when the last token emitted was a virtual delimiter (semicolon or close brace)
    // This indicates we're expecting a fresh declaration to start.
    last_token_was_virtual_delimiter: bool,
    // Diagnostic collector for reporting layout errors.
    diagnostics: ?*diag_mod.DiagnosticCollector,
    // Track when we're inside a pragma {-# ... #-}. Pragmas are transparent to layout.
    inside_pragma: bool,
    // Stack to track explicit delimiter depth (parentheses, brackets, etc.).
    // Per Haskell 2010 §2.7, layout rules don't apply inside explicit delimiters.
    // This is a stack (not just a counter) to allow future extension to quasi-quotes,
    // Template Haskell, and other delimiter types.
    delimiter_stack: std.ArrayListUnmanaged(Token),

    pub fn init(allocator: std.mem.Allocator, lexer: *Lexer) LayoutProcessor {
        return .{
            .allocator = allocator,
            .lexer = lexer,
            .stack = .empty,
            .pending = .empty,
            .peeked_token = null,
            .layout_pending = false,
            .pending_kind = .block,
            .first_token = true,
            .context_just_opened = false,
            .last_token_line = 0,
            .last_token_was_virtual_delimiter = false,
            .diagnostics = null,
            .inside_pragma = false,
            .delimiter_stack = .empty,
        };
    }

    pub fn deinit(self: *LayoutProcessor) void {
        for (self.pending.items) |tok| {
            tok.token.deinit(self.allocator);
        }
        if (self.peeked_token) |tok| {
            tok.token.deinit(self.allocator);
        }
        self.stack.deinit(self.allocator);
        self.pending.deinit(self.allocator);
        self.delimiter_stack.deinit(self.allocator);
    }

    /// Set the diagnostic collector for this layout processor.
    /// Must be called after init but before any tokens are consumed.
    pub fn setDiagnostics(self: *LayoutProcessor, diagnostics: *diag_mod.DiagnosticCollector) void {
        self.diagnostics = diagnostics;
    }

    pub fn nextToken(self: *LayoutProcessor) !LocatedToken {
        if (self.pending.items.len > 0) {
            const p = self.pending.orderedRemove(0);
            // Layout-triggering keywords in the pending queue still need to
            // set `layout_pending` so the next token opens a new context.
            if (self.isLayoutKeyword(p.token)) {
                self.layout_pending = true;
                self.pending_kind = if (p.token == .kw_let) .let_binding else .block;
            }
            // Update delimiter stack for tokens returning from pending queue.
            try self.updateDelimiterStack(p.token);
            return p;
        }

        const tok = if (self.peeked_token) |t| t: {
            self.peeked_token = null;
            break :t t;
        } else self.lexer.nextToken();

        // 2.5. An EOF directly after a layout keyword (e.g. `module M where`)
        //      still opens a layout block. With no following token, that block
        //      is empty (Haskell 2010 §10.3, case 4: n <= m). Defer the EOF so
        //      it closes this empty block before any enclosing implicit
        //      contexts. Tracked in #1002.
        if (tok.token == .eof and self.layout_pending) {
            self.layout_pending = false;
            self.peeked_token = tok;
            try self.pending.append(self.allocator, LocatedToken.init(.v_close_brace, tok.span));
            return LocatedToken.init(.v_open_brace, tok.span);
        }

        // 3. Handle EOF.
        if (tok.token == .eof) {
            return self.handleEOF(tok);
        }

        // 3.5 Handle pragmas - they are transparent to layout.
        // Track when we're inside a pragma and pass through all tokens unchanged.
        if (tok.token == .pragma_open) {
            self.inside_pragma = true;
            try self.updateDelimiterStack(tok.token);
            return tok;
        }
        if (tok.token == .pragma_close) {
            self.inside_pragma = false;
            try self.updateDelimiterStack(tok.token);
            return tok;
        }
        if (self.inside_pragma) {
            try self.updateDelimiterStack(tok.token);
            return tok;
        }

        // Track explicit delimiters to suppress layout inside them.
        // Per Haskell 2010 §2.7, layout rules don't apply inside explicit delimiter pairs.
        // IMPORTANT: We compute skip_layout BEFORE modifying the stack, but we only
        // modify the stack when we're certain we'll return the token (not defer it).
        // This is handled by updateDelimiterStack() called at return points.
        const skip_layout = self.delimiter_stack.items.len > 0;

        // 4. Handle Module-level layout.
        if (self.first_token) {
            self.first_token = false;
            if (tok.token != .kw_module and tok.token != .open_brace) {
                try self.pushContext(tok.span.start.column, .block);
                self.peeked_token = tok;
                return LocatedToken.init(.v_open_brace, tok.span);
            }
        }

        // 5. Explicit braces (Section 10.3, case 2 & 3).
        if (tok.token == .open_brace) {
            self.layout_pending = false;
            try self.pushContext(0, .explicit);
            try self.updateDelimiterStack(tok.token);
            return tok;
        }
        if (tok.token == .close_brace) {
            if (self.peekContext()) |ctx| {
                if (ctx.kind == .explicit) {
                    _ = self.popContext();
                    try self.updateDelimiterStack(tok.token);
                    return tok;
                }
            }
            // If we see '}' but the top of stack is not explicit, it might be a parse error
            // or an implicit context closure handled via the '<' rule of Section 10.3.
            // But usually, an explicit '}' must match an explicit '{'.
            try self.updateDelimiterStack(tok.token);
            return tok;
        }

        // 6. Handle the 'm' rule (new layout context) (Section 10.3, case 4).
        if (self.layout_pending) {
            const kind = self.pending_kind;
            self.layout_pending = false;
            if (tok.token != .open_brace) {
                const n = tok.span.start.column;
                const m = if (self.peekContext()) |ctx| ctx.column else 0;
                if (n > m) {
                    try self.pushContext(n, kind);
                    self.peeked_token = tok;
                    return LocatedToken.init(.v_open_brace, tok.span);
                } else {
                    // Empty layout block: {n} } then process tok again.
                    // Case 4: L (t : ts) (m : ms) = { : } : L (t : ts) ms  if n <= m
                    try self.pending.append(self.allocator, LocatedToken.init(.v_close_brace, tok.span));
                    self.peeked_token = tok;
                    return LocatedToken.init(.v_open_brace, tok.span);
                }
            }
        }

        // 7. Handle existing layout context BEFORE dispatching keywords
        //    (Haskell 2010 Report §10.3, cases 5 & 6).
        //
        //    This must precede the layout-keyword check (step 8) so that a
        //    layout-triggering keyword at a *lower* indentation level correctly
        //    closes the enclosing implicit context before being returned.
        //    Example:
        //      do          -- opens do-context at col 5
        //        let x = 1 -- opens let-context at col 9
        //        let y = 2  -- 'let' at col 5: must close let-context (v_}) first
        //
        //    `kw_in` is handled specially: it closes contexts eagerly via the
        //    pending queue, so we skip the ordinary column comparison for it.
        //
        //    Layout inside explicit delimiters (Haskell 2010 §2.7): the column
        //    rules are suppressed *only* for tokens that belong directly to the
        //    bracketed phrase — i.e. when the innermost layout context was
        //    opened at a shallower delimiter depth than we are now in.  A
        //    `let`/`do`/`of` written *inside* `(...)`/`[...]` still opens a real
        //    layout context (rule below), and the bindings of that context obey
        //    the ordinary column rules.  This is what makes a `let` qualifier in
        //    a list comprehension work:  `[ y | x <- xs, let y = x*2 ]`.
        const owns_inner_context = if (self.peekContext()) |ctx|
            ctx.kind != .explicit and ctx.delim_depth >= self.delimiter_stack.items.len
        else
            false;
        if (skip_layout and !owns_inner_context and tok.token != .kw_in) {
            // No layout context belongs to this delimiter level: the token is
            // part of a bracketed phrase, so emit it verbatim with no virtual
            // delimiters — except a layout keyword, which falls through to step
            // 8 to open its own context.
            if (!self.isLayoutKeyword(tok.token)) {
                self.context_just_opened = false;
                try self.updateDelimiterStack(tok.token);
                return tok;
            }
        } else if (tok.token != .kw_in) {
            const n = tok.span.start.column;

            // A `)`/`]` or a top-level `,` ends the bracketed phrase, and with
            // it any layout context opened inside the current delimiter — that
            // context has no column-based closer because the terminator sits on
            // the same line (e.g. the `]` in `[ y | x <- xs, let y = x*2 ]`, or
            // the `,` in `[ y | x <- xs, let y = x*x, y > 5 ]`).  Contexts owned
            // by an outer delimiter level keep a smaller delim_depth and stay.
            const terminator = switch (tok.token) {
                .close_paren, .close_bracket, .comma => true,
                else => false,
            };
            if (terminator and self.delimiter_stack.items.len > 0) {
                try self.closeContextsAboveDelimiterDepth(self.delimiter_stack.items.len - 1, tok.span);
                if (self.pending.items.len > 0) {
                    try self.pending.append(self.allocator, tok);
                    const result = self.pending.orderedRemove(0);
                    try self.updateDelimiterStack(result.token);
                    return result;
                }
            }

            while (self.peekContext()) |ctx| {
                if (ctx.kind == .explicit) break; // Explicit context — never auto-closed here
                // Stop at a context that belongs to an outer delimiter level:
                // inside `(...)`/`[...]` the column rules do not apply to it
                // (§2.7), so it must not be closed by dedent here.  It is closed
                // instead by its own line-based dedent once the delimiter ends.
                if (ctx.delim_depth < self.delimiter_stack.items.len) break;
                if (n == ctx.column) {
                    // Same column: insert a virtual semicolon (case 5).
                    if (self.context_just_opened) {
                        // Suppress the semicolon for the very first token in a
                        // freshly-opened context (already handled by push).
                        self.context_just_opened = false;
                        break;
                    }
                    try self.pending.append(self.allocator, tok);
                    self.last_token_was_virtual_delimiter = true;
                    return LocatedToken.init(.v_semi, tok.span);
                } else if (n < ctx.column) {
                    // Less indentation: close this context (case 6).
                    _ = self.popContext();
                    self.peeked_token = tok;
                    self.last_token_was_virtual_delimiter = true;
                    return LocatedToken.init(.v_close_brace, tok.span);
                } else {
                    break; // n > ctx.column — token is further right; nothing to close
                }
            }

            // Clear the just_opened flag once we are safely past the first token.
            if (self.peekContext()) |ctx| {
                if (n > ctx.column or ctx.kind == .explicit) {
                    self.context_just_opened = false;
                }
            }
        }

        // 8. Handle layout-triggering keywords (§10.3, case 4).
        //    Reached only after any necessary context closures above.
        if (self.isLayoutKeyword(tok.token)) {
            self.layout_pending = true;
            // Record which keyword triggered this context so we can track kind.
            self.pending_kind = if (tok.token == .kw_let) .let_binding else .block;
            try self.updateDelimiterStack(tok.token);
            return tok;
        }

        // 9. Special case: 'in' keyword closes the innermost implicit `let` context.
        //    Per Haskell 2010 §10.3 rule L5: L (in:ts) (m:ms) = } : L (in:ts) ms  if m /= 0
        //
        //    We scan the stack to find the innermost `let_binding` context and close it
        //    along with any implicit `block` contexts nested inside it.  If no `let_binding`
        //    exists (e.g. explicit `let { } in`), `in` is emitted as-is.
        //
        //    Crucially, we do NOT close outer `block` contexts (from `where`/`do`/`of`) that
        //    are not nested inside the matching `let`.
        if (tok.token == .kw_in) {
            // Find if there's a let_binding context anywhere on the stack.
            const has_let_context = blk: {
                for (self.stack.items) |ctx| {
                    if (ctx.kind == .let_binding) break :blk true;
                }
                break :blk false;
            };
            if (has_let_context) {
                // Close block contexts nested inside the let, then close the let itself.
                while (self.peekContext()) |ctx| {
                    if (ctx.kind == .explicit) break; // explicit { }: stop (shouldn't happen inside let)
                    if (ctx.kind == .let_binding) {
                        // Matching let context — close it and stop.
                        _ = self.popContext();
                        try self.pending.append(self.allocator, LocatedToken.init(.v_close_brace, tok.span));
                        break;
                    }
                    // A block (where/do/of) context nested inside the let bindings: close it.
                    _ = self.popContext();
                    try self.pending.append(self.allocator, LocatedToken.init(.v_close_brace, tok.span));
                }
            }
            if (self.pending.items.len > 0) {
                try self.pending.append(self.allocator, tok);
                const result = self.pending.orderedRemove(0);
                try self.updateDelimiterStack(result.token);
                return result;
            }
            try self.updateDelimiterStack(tok.token);
            return tok;
        }

        // 10. Layout validation: Reject operators at wrong indentation that can't start a declaration.
        //     A common malformed layout is:
        //       f x = x
        //       + 1
        //     where the operator appears on a new line at a column that doesn't match the context,
        //     but also doesn't represent a valid continuation. The layout processor doesn't know
        //     about expression completeness, so we use a heuristic: operators on new lines (different
        //     line from previous token) that are not part of a freshly-opened context and are NOT
        // preceded by an open paren (which would indicate an operator declaration like (+++) :: ...) are rejected.
        if (LayoutProcessor.isDisallowedStarter(tok.token) and !self.context_just_opened) {
            if (tok.span.start.line != self.last_token_line and !self.last_token_was_virtual_delimiter) {
                // Operator on a new line, not after open paren - this is likely malformed layout
                try self.emitLayoutError(tok.span, "operator cannot start a declaration");
            }
        }

        // Track token line for layout validation on next token
        self.last_token_line = tok.span.start.line;

        try self.updateDelimiterStack(tok.token);
        return tok;
    }

    /// Push a layout context, recording the current explicit-delimiter depth so
    /// the context can be closed when its enclosing `(`/`[` is closed.
    /// Callers supply only `column` and `kind`; the delimiter depth is derived
    /// from the processor's own state, keeping the bracket-tracking knowledge
    /// encapsulated here.
    fn pushContext(self: *LayoutProcessor, column: usize, kind: ContextKind) !void {
        try self.stack.append(self.allocator, .{
            .column = column,
            .kind = kind,
            .delim_depth = self.delimiter_stack.items.len,
        });
        if (kind != .explicit) {
            self.context_just_opened = true;
        }
    }

    /// Close every implicit layout context that was opened while nested deeper
    /// than `depth` explicit delimiters, queueing a `v_close_brace` for each.
    ///
    /// Called just before a `)`/`]` is returned: a `let`/`do`/`of` block that
    /// began inside the delimiter pair (Haskell 2010 §3.11 list-comprehension
    /// `let` qualifiers, or a parenthesised `do`) has no column-based closer,
    /// because the closing delimiter sits on the same line.  This is the
    /// layout-side analogue of the Report's parse-error(t) rule (§10.3): the
    /// delimiter that ends the bracketed phrase also ends any layout context
    /// it enclosed.  Explicit `{ }` contexts are never auto-closed.
    fn closeContextsAboveDelimiterDepth(self: *LayoutProcessor, depth: usize, span_val: span_mod.SourceSpan) !void {
        while (self.peekContext()) |ctx| {
            if (ctx.kind == .explicit) break;
            if (ctx.delim_depth <= depth) break;
            _ = self.popContext();
            try self.pending.append(self.allocator, LocatedToken.init(.v_close_brace, span_val));
        }
    }

    fn popContext(self: *LayoutProcessor) ?Context {
        if (self.stack.items.len == 0) return null;
        const ctx = self.stack.items[self.stack.items.len - 1];
        self.stack.items.len -= 1;
        return ctx;
    }

    fn peekContext(self: *LayoutProcessor) ?Context {
        if (self.stack.items.len == 0) return null;
        return self.stack.items[self.stack.items.len - 1];
    }

    fn isLayoutKeyword(self: LayoutProcessor, t: Token) bool {
        _ = self;
        return switch (t) {
            .kw_where, .kw_let, .kw_do, .kw_of => true,
            else => false,
        };
    }

    fn handleEOF(self: *LayoutProcessor, eof_tok: LocatedToken) !LocatedToken {
        // Close all implicit contexts upon EOF.
        while (self.peekContext()) |ctx| {
            if (ctx.kind != .explicit) {
                _ = self.popContext();
                try self.pending.append(self.allocator, LocatedToken.init(.v_close_brace, eof_tok.span));
            } else break;
        }

        if (self.pending.items.len > 0) {
            try self.pending.append(self.allocator, eof_tok);
            return self.pending.orderedRemove(0);
        }
        return eof_tok;
    }

    /// Update delimiter stack for a token we're about to return.
    /// This MUST only be called when we're certain the token will be returned,
    /// not when it might be deferred to pending/peeked_token.
    fn updateDelimiterStack(self: *LayoutProcessor, tok: Token) !void {
        switch (tok) {
            .open_paren, .open_bracket => try self.delimiter_stack.append(self.allocator, tok),
            .close_paren, .close_bracket => {
                // Pop regardless of match - parser will handle mismatches
                if (self.delimiter_stack.items.len > 0) {
                    _ = self.delimiter_stack.pop();
                }
            },
            else => {},
        }
    }

    /// Check if a token is an operator that cannot start a new declaration.
    /// This is used to detect malformed layout like:
    ///   f x = x
    ///   + 1   -- operator at module level, invalid
    fn isDisallowedStarter(token: Token) bool {
        return switch (token) {
            .varsym, .consym => true,
            .minus, .bang, .dot => true,
            .equals, .kw_where, .kw_let, .kw_do, .kw_in, .kw_of, .kw_class, .kw_instance, .kw_data => false,
            else => false,
        };
    }

    /// Emit a layout error for a token that violates layout rules.
    fn emitLayoutError(self: *LayoutProcessor, span_val: span_mod.SourceSpan, message: []const u8) !void {
        if (self.diagnostics) |diags| {
            const owned_msg = try self.allocator.dupe(u8, message);
            try diags.emit(self.allocator, diag_mod.Diagnostic{
                .severity = .@"error",
                .code = .parse_error,
                .span = span_val,
                .message = owned_msg,
            });
        }
    }
};

// ── Tests ─────────────────────────────────────────────────────────────

test "Layout: module-level" {
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator, "main = putStrLn \"hi\"", 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    // L (<m>:ts) (ms) = {n} : L (ts) (n:ms)
    try expectToken(&layout, .v_open_brace);
    try expectToken(&layout, Token{ .varid = "main" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .varid = "putStrLn" });
    try expectToken(&layout, Token{ .lit_string = "hi" });
    try expectToken(&layout, .v_close_brace);
    try expectToken(&layout, .eof);
}

test "Layout: let-in semicolon and closing" {
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator,
        \\main = let x = 1
        \\           y = 2
        \\       in x + y
    , 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    try expectToken(&layout, .v_open_brace); // Module
    try expectToken(&layout, Token{ .varid = "main" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, .kw_let);
    try expectToken(&layout, .v_open_brace); // Let context
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .lit_integer = 1 });
    try expectToken(&layout, .v_semi);
    try expectToken(&layout, Token{ .varid = "y" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .lit_integer = 2 });
    try expectToken(&layout, .v_close_brace);
    try expectToken(&layout, .kw_in);
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, Token{ .varsym = "+" });
    try expectToken(&layout, Token{ .varid = "y" });
    try expectToken(&layout, .v_close_brace);
    try expectToken(&layout, .eof);
}

test "Layout: nested blocks" {
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator,
        \\main = do
        \\  let x = 1
        \\  print x
    , 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    try expectToken(&layout, .v_open_brace); // Module
    try expectToken(&layout, Token{ .varid = "main" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, .kw_do);
    try expectToken(&layout, .v_open_brace); // do context
    try expectToken(&layout, .kw_let);
    try expectToken(&layout, .v_open_brace); // let context
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .lit_integer = 1 });
    try expectToken(&layout, .v_close_brace); // let closes because 'print' is at col 3 (same as 'let')
    try expectToken(&layout, .v_semi); // 'print' is in 'do' context, same col as 'let'
    try expectToken(&layout, Token{ .varid = "print" });
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .v_close_brace); // Close do
    try expectToken(&layout, .v_close_brace); // Close module
    try expectToken(&layout, .eof);
}

test "Layout: actual empty block" {
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator,
        \\f = where
        \\x = 1
    , 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    try expectToken(&layout, .v_open_brace); // Module
    try expectToken(&layout, Token{ .varid = "f" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, .kw_where);
    try expectToken(&layout, .v_open_brace); // where starting
    try expectToken(&layout, .v_close_brace); // 'x' is at col 1, where was at col 5. 1 <= 5, so empty block.
    try expectToken(&layout, .v_semi); // 'x' starts new decl in module context
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .lit_integer = 1 });
    try expectToken(&layout, .v_close_brace); // module
    try expectToken(&layout, .eof);
}

test "Layout: empty module body at EOF" {
    // Regression test for #1002: a module whose `where` is followed directly by
    // EOF must still open an empty layout block (Haskell 2010 §10.3, case 4).
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator, "module M where", 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    try expectToken(&layout, .kw_module);
    try expectToken(&layout, Token{ .conid = "M" });
    try expectToken(&layout, .kw_where);
    try expectToken(&layout, .v_open_brace);
    try expectToken(&layout, .v_close_brace);
    try expectToken(&layout, .eof);
}

test "Layout: empty module body at EOF closes enclosing context" {
    // The empty block opened at EOF must close before any enclosing implicit
    // context (here the module body), preserving nesting order (#1002).
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator,
        \\module M where
        \\f = x where
    , 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    try expectToken(&layout, .kw_module);
    try expectToken(&layout, Token{ .conid = "M" });
    try expectToken(&layout, .kw_where);
    try expectToken(&layout, .v_open_brace); // module body (opened at `f`)
    try expectToken(&layout, Token{ .varid = "f" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .kw_where);
    try expectToken(&layout, .v_open_brace); // empty where body at EOF
    try expectToken(&layout, .v_close_brace); // close inner empty where
    try expectToken(&layout, .v_close_brace); // close module body
    try expectToken(&layout, .eof);
}

test "Layout: explicit overrides" {
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator, "main = let { x = 1; y = 2 } in x", 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    try expectToken(&layout, .v_open_brace); // Module
    try expectToken(&layout, Token{ .varid = "main" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, .kw_let);
    try expectToken(&layout, .open_brace);
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .lit_integer = 1 });
    try expectToken(&layout, .semi);
    try expectToken(&layout, Token{ .varid = "y" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .lit_integer = 2 });
    try expectToken(&layout, .close_brace);
    try expectToken(&layout, .kw_in);
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .v_close_brace);
    try expectToken(&layout, .eof);
}

test "Layout: let-in inside where — in does not close where context" {
    // Regression test for the bug where `in` was consuming outer `where`/`do` contexts.
    // Stack during parsing: [module(1), where(5), let(18)]
    // When `in` fires at col 14, it should close ONLY the let(18) context, not where(5).
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator,
        \\w = result
        \\  where
        \\    result = let a = 1
        \\                 b = 2
        \\             in a + b
    , 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    try expectToken(&layout, .v_open_brace); // Module context
    try expectToken(&layout, Token{ .varid = "w" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .varid = "result" });
    try expectToken(&layout, .kw_where);
    try expectToken(&layout, .v_open_brace); // where context at col 5
    try expectToken(&layout, Token{ .varid = "result" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, .kw_let);
    try expectToken(&layout, .v_open_brace); // let context at col 18
    try expectToken(&layout, Token{ .varid = "a" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .lit_integer = 1 });
    try expectToken(&layout, .v_semi); // b at same col 18
    try expectToken(&layout, Token{ .varid = "b" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .lit_integer = 2 });
    // 'in' at col 14 < 18: closes let context only (NOT where context)
    try expectToken(&layout, .v_close_brace); // close let context
    try expectToken(&layout, .kw_in);
    try expectToken(&layout, Token{ .varid = "a" });
    try expectToken(&layout, Token{ .varsym = "+" });
    try expectToken(&layout, Token{ .varid = "b" });
    // EOF closes where and module contexts
    try expectToken(&layout, .v_close_brace); // close where context
    try expectToken(&layout, .v_close_brace); // close module context
    try expectToken(&layout, .eof);
}

test "Layout: export list with blank lines" {
    // Regression test for #543 - blank lines inside parentheses should not
    // trigger virtual token injection
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator,
        \\module Foo(bar,baz,quux) where x = 1
    , 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    // No v_open_brace because first token is `module` keyword
    try expectToken(&layout, .kw_module);
    try expectToken(&layout, Token{ .conid = "Foo" });
    try expectToken(&layout, .open_paren);
    try expectToken(&layout, Token{ .varid = "bar" });
    try expectToken(&layout, .comma);
    try expectToken(&layout, Token{ .varid = "baz" });
    try expectToken(&layout, .comma);
    try expectToken(&layout, Token{ .varid = "quux" });
    try expectToken(&layout, .close_paren);
    try expectToken(&layout, .kw_where);
    try expectToken(&layout, .v_open_brace);
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .lit_integer = 1 });
    try expectToken(&layout, .v_close_brace);
    try expectToken(&layout, .eof);
}

test "Layout: parenthesized expression with different indentation" {
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator,
        \\main = (foo
        \\  bar)
    , 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    try expectToken(&layout, .v_open_brace);
    try expectToken(&layout, Token{ .varid = "main" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, .open_paren);
    try expectToken(&layout, Token{ .varid = "foo" });
    try expectToken(&layout, Token{ .varid = "bar" });
    try expectToken(&layout, .close_paren);
    try expectToken(&layout, .v_close_brace);
    try expectToken(&layout, .eof);
}

test "Layout: nested parentheses with blank lines" {
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator,
        \\main = ((foo
        \\  bar)
        \\    baz)
    , 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    try expectToken(&layout, .v_open_brace);
    try expectToken(&layout, Token{ .varid = "main" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, .open_paren);
    try expectToken(&layout, .open_paren);
    try expectToken(&layout, Token{ .varid = "foo" });
    try expectToken(&layout, Token{ .varid = "bar" });
    try expectToken(&layout, .close_paren);
    try expectToken(&layout, Token{ .varid = "baz" });
    try expectToken(&layout, .close_paren);
    try expectToken(&layout, .v_close_brace);
    try expectToken(&layout, .eof);
}

test "Layout: case with list patterns" {
    // Regression test - list patterns should not interfere with layout
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator,
        \\f xs = case xs of
        \\  [] -> "empty"
        \\  x -> x
    , 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    try expectToken(&layout, .v_open_brace);
    try expectToken(&layout, Token{ .varid = "f" });
    try expectToken(&layout, Token{ .varid = "xs" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, .kw_case);
    try expectToken(&layout, Token{ .varid = "xs" });
    try expectToken(&layout, .kw_of);
    try expectToken(&layout, .v_open_brace); // layout context from 'of'
    try expectToken(&layout, .open_bracket);
    try expectToken(&layout, .close_bracket);
    try expectToken(&layout, .arrow_right);
    try expectToken(&layout, Token{ .lit_string = "empty" });
    try expectToken(&layout, .v_semi); // semicolon before next pattern
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .arrow_right);
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .v_close_brace); // close 'of' context
    try expectToken(&layout, .v_close_brace); // close module context
    try expectToken(&layout, .eof);
}

test "Layout: let qualifier inside list comprehension" {
    // Regression test for #734.  A `let` block that begins inside `[...]` must
    // still open a layout context (v_open_brace) and be closed by the matching
    // `]` (v_close_brace), so the parser's expectOpenBrace/expectCloseBrace pair
    // around the let-qualifier declarations is satisfied.
    const allocator = std.testing.allocator;
    var lexer = Lexer.init(allocator, "main = print [y | x <- xs, let y = x * 2]", 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    try expectToken(&layout, .v_open_brace); // module
    try expectToken(&layout, Token{ .varid = "main" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .varid = "print" });
    try expectToken(&layout, .open_bracket);
    try expectToken(&layout, Token{ .varid = "y" });
    try expectToken(&layout, .pipe);
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .arrow_left);
    try expectToken(&layout, Token{ .varid = "xs" });
    try expectToken(&layout, .comma);
    try expectToken(&layout, .kw_let);
    try expectToken(&layout, .v_open_brace); // let qualifier context, inside the brackets
    try expectToken(&layout, Token{ .varid = "y" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, Token{ .varsym = "*" });
    try expectToken(&layout, Token{ .lit_integer = 2 });
    try expectToken(&layout, .v_close_brace); // ']' closes the let context
    try expectToken(&layout, .close_bracket);
    try expectToken(&layout, .v_close_brace); // module
    try expectToken(&layout, .eof);
}

fn expectToken(layout: *LayoutProcessor, expected: anytype) !void {
    const tok = try layout.nextToken();
    defer tok.token.deinit(layout.allocator);
    const T = @TypeOf(expected);
    if (T == Token) {
        try std.testing.expectEqualDeep(expected, tok.token);
    } else if (T == @TypeOf(.foo)) {
        const tag: std.meta.Tag(Token) = tok.token;
        if (tag != expected) {
            std.debug.print("Expected tag {s}, got {s}\n", .{ @tagName(expected), @tagName(tag) });
            return error.TestExpectedEqual;
        }
    } else {
        const expected_token: Token = expected;
        try std.testing.expectEqualDeep(expected_token, tok.token);
    }
}

test "Layout: multi-line let qualifier inside list comprehension" {
    // Regression test for #734.  A `let` qualifier inside `[...]` may span
    // multiple lines; its bindings follow the ordinary column rules (a `v_semi`
    // between aligned bindings), and the matching `]` closes the context.  The
    // continuation `b` is padded so it aligns exactly under the first binding
    // `a` (kw_let starts at col 32, so `a` is at col 36 → 35 leading spaces).
    const allocator = std.testing.allocator;
    const src = "  print [a + b | x <- [1,2,3], let a = x\n" ++ (" " ** 35) ++ "b = x]";
    var lexer = Lexer.init(allocator, src, 0);
    var layout = LayoutProcessor.init(allocator, &lexer);
    defer layout.deinit();

    try expectToken(&layout, .v_open_brace); // module
    try expectToken(&layout, Token{ .varid = "print" });
    try expectToken(&layout, .open_bracket);
    try expectToken(&layout, Token{ .varid = "a" });
    try expectToken(&layout, Token{ .varsym = "+" });
    try expectToken(&layout, Token{ .varid = "b" });
    try expectToken(&layout, .pipe);
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .arrow_left);
    try expectToken(&layout, .open_bracket);
    try expectToken(&layout, Token{ .lit_integer = 1 });
    try expectToken(&layout, .comma);
    try expectToken(&layout, Token{ .lit_integer = 2 });
    try expectToken(&layout, .comma);
    try expectToken(&layout, Token{ .lit_integer = 3 });
    try expectToken(&layout, .close_bracket);
    try expectToken(&layout, .comma);
    try expectToken(&layout, .kw_let);
    try expectToken(&layout, .v_open_brace); // let qualifier context
    try expectToken(&layout, Token{ .varid = "a" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .v_semi); // second binding aligned under the first
    try expectToken(&layout, Token{ .varid = "b" });
    try expectToken(&layout, .equals);
    try expectToken(&layout, Token{ .varid = "x" });
    try expectToken(&layout, .v_close_brace); // ']' closes the let context
    try expectToken(&layout, .close_bracket);
    try expectToken(&layout, .v_close_brace); // module
    try expectToken(&layout, .eof);
}
