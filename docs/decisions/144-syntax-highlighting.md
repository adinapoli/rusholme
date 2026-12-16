# Decision 144: Syntax Highlighting for `rhc parse` Output

**Status:** Accepted — token-driven highlighting over rendered text
**Date:** 2026-12-16
**Issue:** [#144](https://github.com/adinapoli/rusholme/issues/144)

## Context

`rhc parse` pretty-prints the AST produced by the parser. The output is plain
text and is also covered by golden tests, so any highlighting must be an
opt-in CLI presentation layer: plain output must stay byte-for-byte identical.

Issue #144 asks for ANSI highlighting of keywords, constructors/types,
literals, and operators, `--color` / `--no-color` flags, terminal
auto-detection, and respect for the `NO_COLOR` convention. It also asks for a
decision document evaluating the candidate approaches.

## Evaluation Criteria

1. **Correctness on rendered output.** Highlighting runs over pretty-printed
   Haskell, whose formatting is synthetic and not byte-identical to the
   original source.
2. **Dependency and build footprint.** Rusholme uses Zig 0.16 and is built
   through Nix for native, JIT, and WASM targets; new C dependencies carry
   version, cross-compilation, and maintenance costs.
3. **Plain-output determinism.** Golden tests compare `rhc parse` output;
   highlighting must not perturb the uncoloured path or the pretty-printer.
4. **Implementation locality.** The concern belongs to the CLI rendering
   layer, not to the AST, parser, or pretty-printer.
5. **Reuse of existing compiler knowledge.** Rusholme already has a Haskell
   lexer with `SourceSpan` tracking.
6. **Extensibility.** The same mechanism should be reusable for other
   rendered outputs without re-architecting.

## Options Considered

### 1. Tree-sitter + `tree-sitter-haskell`

Parse the rendered output with the tree-sitter C runtime and the official
Haskell grammar, then apply highlight queries.

- **Pros:** mature grammar and highlight queries; accurate for arbitrary
  Haskell source; already has Zig bindings.
- **Cons:** introduces a C runtime and a separate grammar version into every
  build target (including WASM and the Nix build); the grammar duplicates
  lexical work Rusholme already performs; tree-sitter's grammar can diverge
  from Rusholme's accepted Haskell subset; highlight queries would need to
  be vendored and maintained. For a CLI presentation feature this dependency
  cost is disproportionate.

### 2. AST-driven highlighting in the pretty-printer

Emit ANSI escape sequences directly while walking the AST in
`src/frontend/pretty.zig`.

- **Pros:** no re-lexing; the printer knows semantic node kinds; no external
  dependency.
- **Cons:** couples presentation styling to the pretty-printer and threatens
  the byte-identical plain-output invariant (every print helper needs a
  colour-aware branch). Many categories are lexical rather than AST-level
  (operators inside identifiers/patterns, token-level pragmas), and golden
  tests would need a parallel coloured path.

### 3. Hybrid: tree-sitter sourced via Nix

Use tree-sitter for highlighting, sourcing the runtime/grammar through Nix to
match the project's "leverage battle-tested C libraries" mantra.

- **Pros:** the highlighter is mature and the Nix derivation pins its source
  reproducibly; no hand-written lexical mapping.
- **Cons:** all of tree-sitter's costs remain: C runtime linking on every
  backend, grammar/query maintenance, and a second parser for text Rusholme
  already lexes. Nix makes the dependency reproducible but does not remove it.
  Worth revisiting only if Rusholme later highlights arbitrary source files
  for an editor/LSP integration, where an incremental external parser adds
  value beyond `rhc parse` pretty output.

### 4. Token-driven highlighting over rendered text (chosen)

Run Rusholme's existing frontend lexer over the pretty-printed text in a
CLI-only module (`src/cli/highlight.zig`), map each `LocatedToken`'s
`SourceSpan` to a byte range, and wrap styled tokens in ANSI SGR sequences.
Colour policy lives in `src/cli/color.zig`.

- **Pros:** zero new dependencies; reuses the lexer and its `SourceSpan`
  contract; leaves `pretty.zig` and all golden outputs untouched; plain output
  remains the default path; failures (lexer error or unmappable spans) fall
  back to plain text rather than emitting broken escapes; small, testable
  surface confined to the CLI.
- **Cons:** highlights lexically, not semantically; the keyword/operator
  mapping must stay in sync with `lexer.Token` (the exhaustive switch makes
  changes compile-time visible); the lexer must report exact `(line, column)`
  spans over multi-byte/escaped text and its lookahead paths must rewind line
  and column together.

## Recommendation

**Adopt option 4: token-driven highlighting over the rendered output.**

### Rationale

1. **No new dependency** — avoids adding a C parser runtime to the Nix build
   and every compilation target for a cosmetic CLI feature.
2. **Preserves the pipeline boundary** — the AST, parser, and pretty-printer
   remain colour-agnostic; highlighting is a rendering concern in `src/cli/`.
3. **Keeps golden and plain output stable** — `rhc parse` without colour
   produces the exact same bytes as before; stripping ANSI from coloured
   output yields the plain output (covered by e2e tests).
4. **Reuses the single source of truth for Haskell lexing** — the same lexer
   that drives the compiler classifies keywords, literals, constructors, and
   operators. Fixing lexer span preservation for lookahead and escapes
   benefits diagnostics too.
5. **Safe degradation** — any lexer error or non-monotonic span causes a
   fallback to plain text, never corrupted output.

### CLI contract

- `rhc parse --color <auto|always|never>` (default `auto`).
- `rhc parse --no-color` is the flag spelling of `--color never`. Supplying
  both `--color` and `--no-color` is a usage error rather than an ambiguous
  silent precedence; errors are rendered through the structured diagnostic
  pipeline.
- `always` emits colour even on a pipe and overrides `NO_COLOR`; `never`
  suppresses colour unconditionally.
- `auto` emits colour only when stdout is a TTY and `NO_COLOR` is absent or
  empty (per <https://no-color.org/>).
- Other subcommands reject `--color` instead of silently ignoring it.

### Comments and pragmas

Comments are consumed by the lexer before tokens reach the parser, and the
AST pretty-printer does not emit pragmas. Rendered `rhc parse` output
therefore never contains comment or pragma tokens, so the highlighter exposes
no comment style; those lexer token variants remain explicitly uncoloured in
the exhaustive switch. A future raw-source highlighter (which could justify
revisiting tree-sitter) would add a comment style at that point.

### Known limitations

- Highlighting is lexical only: it does not distinguish types from
  constructors or bound variables from free variables.
- Only `rhc parse` accepts colour; extending other IR dumps requires opting
  them into the same CLI layer.
- The token-style switch must be updated when new `Token` variants are added,
  which the compiler enforces via exhaustiveness.

## References

- Issue [#144](https://github.com/adinapoli/rusholme/issues/144)
- Issue [#292](https://github.com/adinapoli/rusholme/issues/292) (CLI argument
  parsing with zig-clap)
- `src/cli/color.zig`, `src/cli/highlight.zig`, `src/frontend/lexer.zig`
- `tests/repl/cli_e2e_tests.zig` (`rhc parse` highlighting e2e coverage)
- `docs/decisions/292-cli-argument-parsing.md`
- `tree-sitter-haskell`: <https://github.com/tree-sitter/tree-sitter-haskell>
- `zig-tree-sitter`: <https://github.com/tree-sitter/zig-tree-sitter>
- `NO_COLOR` convention: <https://no-color.org/>
