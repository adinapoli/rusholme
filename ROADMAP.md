# Rusholme Roadmap

> Auto-generated from GitHub issues. Each issue links to its tracker.
> **Starting points** (zero dependencies): #1✓, #2✓, #17✓, #22✓, #24✓, #27✓, #53✓, #85✓, #527✓, #530✓, #62⚡, #66, #68, #107✓

**Architecture Decisions:**
- **#0001**: PrimOps and RTS Architecture — defines the contract between compiler and runtime via ~15-30 primitive operations. See `docs/decisions/0001-primops-and-rts-architecture.md`.

**Recent Progress (2026-04-03):**
- ✓ #538: Parser cannot handle `(-)` in export lists (PR #688 merged)
- ✓ #617: Show Char and Show String escape sequence handling (PR #681 merged)
- ✓ #621: Unit and integer 0 indistinguishable in JIT formatting (PR merged)
- ✓ #675: Package store: replace hardcoded VERSION constant (PR merged)
- ✓ #676: Package store: platform-independent path separators (PR #685 merged)
- ✓ #651: Implement `rhc-pkg` tool (PR merged)
- ✓ #652: Add `--package-db` flag to `rhc` compiler (PR merged)

**Recent Progress (2026-03-23):**
- ✓ #624: Fix integer/pointer discrimination via low-bit tagging (PR #625 merged)
- ✓ #618: Fix dictionary-passing codegen and enable polymorphic Show instances (PR #622 merged)
- ✓ #612: Show typeclass infrastructure and REPL display improvements (PRs #614, #619 merged)
- ✓ #609: Implement string-as-[Char] and Prelude loading for native JIT REPL (PR #611 merged)

**Recent Progress (2026-03-08):**
- ✓ #75: Implement basic REPL loop (PR #486 merged — consolidation, multiline, :load, diagnostics)
- ✓ #64: Implement end-to-end test runner (PR merged)
- ✓ #477: Resolve WASM external imports via RTS cross-compilation (PR #481 merged)

**Recent Progress (2026-03-04):**
- ✓ #477: Implement cross-platform IO for WASM target (LLVM runtime)
- ✓ #481: Implement cross-platform IO for WASM target (PR #481 merged)
- ✓ #75: Implement basic REPL loop (PR #485 opened for review)
- ✓ #55: Implement LLVM codegen for GRIN expressions (M1 scope: App with PrimOpMapping, BUILDING.md)
- ✓ #321: End-to-end integration test: main = putStrLn "Hello" through GRIN evaluator

**Recent Progress (2026-02-27):**
- ✓ #425: Fix GRIN→LLVM codegen for programs with ADTs and higher-order functions

**Recent Progress (2026-02-26):**
- ✓ #407: Multiple equations not accepted (renamer Prelude shadowing + desugar InfixApp crash)
- ✓ #63: Implement golden/snapshot test runner (Core output comparison, `RUSHOLME_GOLDEN_UPDATE` mode) — PR #416 merged
- ✓ #377: Tier 2 match compiler — nested patterns, as-patterns, tuples, infix cons — PR #419 merged
- ✓ #384: Implement rts_eval Ind-following for GRIN runtime — PR #424 merged
- ✓ #385: Implement proper heap node field storage for GRIN values — PR #423 merged

**Recent Progress (2026-02-24):**
- ✓ #361: Implement remaining RExpr variants in desugarer
- ✓ #359: sc017_string_char_literals.hs doesn't pass the core desugaring
- ✓ #347: Implement proper backpatching for recursive let bindings in GRIN translator
- ✓ #351: Custom ADT type unification failures
- ✓ #350: Multi-equation function definitions treated as duplicates
- ✓ #349: Desugarer panics on unsolved metavariables in HType.toCore
- ✓ #317: Handle partial and over-application in Core→GRIN translation
- ✓ #315: Generate whole-program eval and apply functions for GRIN
- ✓ #320: Implement GRIN evaluator for App and Case expressions
- ✓ #319: Implement GRIN evaluator for simple expressions
- ✓ #318: Implement GRIN evaluator state: heap, environment, and function table
- ✓ #316: Add validation for duplicate record field names in data types
- ✓ #304: Fix unifier to handle rigid type (skolem) unification
- ✓ #139: Implement parser: field selectors

**Recent Progress (2026-02-23):**
- ✓ #314: Implement Core to GRIN translation for simple expressions
- ✓ #313: Implement lambda lifting pass on Core IR
- ✓ #330: Define PrimOps and implement GRIN evaluator dispatch

**Recent Progress (2026-02-22):**
- ✓ #184: typechecker: bidirectional signature checking for rank-N polymorphism
- ✓ #41: Implement GRIN IR pretty-printer
- ✓ #35: Implement Core IR pretty-printer
- ✓ #38: Implement desugarer / elaborator (typed AST → Core IR)
- ✓ #42: Research: Core to GRIN translation strategy
- ✓ #39: Implement Core lint (type-check Core IR for internal consistency)
- ✓ #277: Research: Thunk representation for Rusholme's runtime

**Recent Progress (2026-02-21):**
- ✓ #310: Core-checking sc004_record_syntax.hs doesn't recognise record functions
- ✓ #307: Core-checking sc004_record_syntax trigger renamer bug
- ✓ #302: core check doesn't work for sc004 (record syntax)
- ✓ #298: calling `core` on sc003_data_types.hs emits 0 bindings
- ✓ #288: Research: Evaluate zig-graph for dependency and analysis graphs
- ✓ #248: Improve diagnostics for typechecker cycle detection panics
- ✓ #246: Audit usages of `while(true)`
- ✓ #236: typechecker errors lack source file name and spans - shows '<unknown>:0:0-0'
- ✓ #183: typechecker: let-binding type signatures are ignored
- ✓ #216: ast: add LetQualifier variant to Qualifier for list comprehension let-bindings
- ✓ #218: Parser: backtick left sections with compound LHS
- ✓ #207: parser: layout rule too permissive — bad indentation accepted instead of rejected
- ✓ #250: Make `vtt-parser` program parse (VTT file added as test case)
- ✓ #263: typechecker: mutually recursive let-bindings with type signatures

**Recent Progress (2026-02-20):**
- ✓ #205: parser: record syntax in newtype declarations
- ✓ #256: lexer+parser: quasi-quotation syntax ([name| ... |])
- ✓ #255: lexer: LANGUAGE pragma support ({-# LANGUAGE #-})
- ✓ #254: lexer: string literal keyword parsing (resolved by quasiquotation fix)
- ✓ #252: parser: TypeApplications extension (e @Type)

**Recent Progress (2026-02-19):**
- ✓ #198: parser: operator function definitions and type signatures ((|>) x y = ...)
- ✓ #202: parser: fix operator sections with consym operators ((p ++) fails)
- ✓ #203: parser: fix where-clause after do-block (layout rule closes do context incorrectly)
- ✓ #193: lexer+parser: backtick infix operator syntax (`f`)
- ✓ #195: parser: superclass context in class declarations (class (Eq a) => ...)
- ✓ #204: parser: default method implementations in class declarations
- ✓ #136: parser: list comprehensions [e | x <- xs]

**Recent Progress (2026-02-18):**
- ✓ #196: parser: as-patterns (x@pat) in case alternatives and function args
- ✓ #194: parser: let-without-in as a do-statement binding
- ✓ #201: parser: negative float literal parsing (-3.14)
- ✓ #192: parser: arithmetic sequences ([e..], [e,e..], [e..e], [e,e..e])
- ✓ #65: Expanded parser test coverage to GHC-style should_compile / should_fail suite (62 new tests, 433 total); filed issues #192–#207 for discovered parser gaps
- ✓ #36: Implement Hindley-Milner type inference engine (Algorithm W) with let-polymorphism
- ✓ #174: Fix over-generalisation in generalisePtr (active-variables condition, Damas & Milner §3)
- ✓ #160: Migrate TyEnv lookup to Unique IDs
- ✓ #161: Wire built-ins to stable Unique IDs

**Recent Progress (2026-02-16):**
- ✓ #85: Lexer support for numeric literals (Dec, Hex, Oct, Bin, Float)
- ✓ #86: Lexer support for string and character literals (Escapes, Gaps, Mnemonics)
- ✓ #25: Lexer support for Identifiers, Keywords and Operators
- ✓ #26: Implement full Haskell 2010 layout rule

**Recent Progress (2026-02-15):**
- ✓ #1: GitHub Actions CI upgraded to Nix 2.18
- ✓ #17: SourceSpan and SourcePos types implemented
- ✓ #18: Diagnostic ADT implemented (structured error data)
- ✓ #22: Parser technique researched (hand-written recursive descent chosen)
- ✓ #23: Haskell lexer token types defined (full Haskell 2010 set)
- ✓ #24: Unicode character classification implemented
- ✓ #27: Full Haskell AST types defined
- ✓ #53: LLVM C API bindings created

---

## M0: Project Infrastructure

### CI & Project Layout

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#1](https://github.com/adinapoli/rusholme/issues/1) | Set up GitHub Actions CI via Nix flake | — | :green_circle: |
| [#2](https://github.com/adinapoli/rusholme/issues/2) | Establish modular project layout (src/ split by pipeline stage) | — | :green_circle: |
| [#225](https://github.com/adinapoli/rusholme/issues/225) | infra: track libxev for future parallel compilation and LSP async I/O | — | :white_circle: |
| [#290](https://github.com/adinapoli/rusholme/issues/290) | Research: Evaluate toposort library for dependency ordering | — | :green_circle: |
| [#288](https://github.com/adinapoli/rusholme/issues/288) | Research: Evaluate zig-graph for dependency and analysis graphs | — | :green_circle: |
| [#287](https://github.com/adinapoli/rusholme/issues/287) | Research: Evaluate zon2nix and zig2nix for Nix integration | — | :green_circle: |
| [#291](https://github.com/adinapoli/rusholme/issues/291) | Research: Evaluate benchmarking libraries (zBench, poop) | — | :green_circle: |
| [#292](https://github.com/adinapoli/rusholme/issues/292) | Research: Evaluate CLI argument parsing libraries (zig-clap, yazap, zli) | — | :green_circle: |
| [#295](https://github.com/adinapoli/rusholme/issues/295) | Research: Evaluate alternative allocators for compilation phases | — | :white_circle: |
| [#971](https://github.com/adinapoli/rusholme/issues/971) | Update to Zig 0.17 | — | :white_circle: |
| [#978](https://github.com/adinapoli/rusholme/issues/978) | Add per-suite test steps and a working -Dtest-filter to build.zig | — | :green_circle: |
| [#980](https://github.com/adinapoli/rusholme/issues/980) | cli-e2e and wasm-e2e results stay cached after rhc/repl.wasm change (stale passes) | — | :green_circle: |

### Epic [#3](https://github.com/adinapoli/rusholme/issues/3): Structured Error Diagnostics

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#17](https://github.com/adinapoli/rusholme/issues/17) | Define SourceSpan and SourcePos types | — | :green_circle: |
| [#18](https://github.com/adinapoli/rusholme/issues/18) | Define Diagnostic ADT (errors as structured data, not strings) | [#17](https://github.com/adinapoli/rusholme/issues/17) | :green_circle: |
| [#19](https://github.com/adinapoli/rusholme/issues/19) | Implement DiagnosticCollector for accumulating errors across modules | [#18](https://github.com/adinapoli/rusholme/issues/18) | :green_circle: |
| [#20](https://github.com/adinapoli/rusholme/issues/20) | Implement terminal diagnostic renderer with source snippets | [#18](https://github.com/adinapoli/rusholme/issues/18) | :green_circle: |
| [#21](https://github.com/adinapoli/rusholme/issues/21) | Implement JSON diagnostic renderer | [#18](https://github.com/adinapoli/rusholme/issues/18) | :green_circle: |
| [#89](https://github.com/adinapoli/rusholme/issues/89) | Terminal Renderer: Source Code Snippets with Context | [#20](https://github.com/adinapoli/rusholme/issues/20) | :green_circle: |

### Epic [#11](https://github.com/adinapoli/rusholme/issues/11): Testing Infrastructure

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#62](https://github.com/adinapoli/rusholme/issues/62) | Set up Zig test harness and project test structure | — | :green_circle: |
| [#63](https://github.com/adinapoli/rusholme/issues/63) | Implement golden/snapshot test runner | [#62](https://github.com/adinapoli/rusholme/issues/62) | :green_circle: |
| [#64](https://github.com/adinapoli/rusholme/issues/64) | Implement end-to-end test runner (compile + run + check stdout) | [#63](https://github.com/adinapoli/rusholme/issues/63) | :green_circle: |
| [#65](https://github.com/adinapoli/rusholme/issues/65) | Research and import simple test programs from GHC's testsuite | [#63](https://github.com/adinapoli/rusholme/issues/63) | :green_circle: |
| [#415](https://github.com/adinapoli/rusholme/issues/415) | testing: add parse and GRIN output golden variants to test runner | [#63](https://github.com/adinapoli/rusholme/issues/63) | :green_circle: |
| [#460](https://github.com/adinapoli/rusholme/issues/460) | e2e runner: capture and assert stderr output | [#64](https://github.com/adinapoli/rusholme/issues/64) | :green_circle: |
| [#462](https://github.com/adinapoli/rusholme/issues/462) | Add M2 Prelude reminder for enabling e2e tests | [#64](https://github.com/adinapoli/rusholme/issues/64) | :green_circle: |
| [#956](https://github.com/adinapoli/rusholme/issues/956) | Bench suite reports phantom double-digit regressions from unrelated boot-library growth | [#109](https://github.com/adinapoli/rusholme/issues/109) | :white_circle: |
| [#620](https://github.com/adinapoli/rusholme/issues/620) | Unit tests with JIT eval must disable show-wrapping to avoid IPC deadlock | — | :white_circle: |
| [#932](https://github.com/adinapoli/rusholme/issues/932) | repl-tests run step prints "failed command" on a passing build and corrupts progress output | — | :white_circle: |
| [#1005](https://github.com/adinapoli/rusholme/issues/1005) | testing: audit stale skip:/xfail: directives in golden and e2e properties files | — | :white_circle: |
| [#1023](https://github.com/adinapoli/rusholme/issues/1023) | tests: strengthen --no-color/structured-CLI-diagnostic coverage for rhc parse | — | :white_circle: |

### Epic [#106](https://github.com/adinapoli/rusholme/issues/106): Zero-Leak Compiler

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#107](https://github.com/adinapoli/rusholme/issues/107) | Research: Zero-leak enforcement strategy (GPA vs Valgrind vs hybrid) | — | :green_circle: |
| [#108](https://github.com/adinapoli/rusholme/issues/108) | Enforce std.testing.allocator in all tests and add GPA to main.zig | [#107](https://github.com/adinapoli/rusholme/issues/107) | :green_circle: |
| [#109](https://github.com/adinapoli/rusholme/issues/109) | Add Valgrind CI step for C interop leak detection | [#107](https://github.com/adinapoli/rusholme/issues/107) | :white_circle: |
| [#110](https://github.com/adinapoli/rusholme/issues/110) | Document zero-leak policy in CONTRIBUTING.md and DESIGN.md | [#107](https://github.com/adinapoli/rusholme/issues/107) | :green_circle: |
| [#246](https://github.com/adinapoli/rusholme/issues/246) | infra: Audit usages of `while(true)` for potential improvements | — | :green_circle: |
| [#741](https://github.com/adinapoli/rusholme/issues/741) | Session/ReplServer leak all state under a checked allocator (deinit incomplete) | — | :white_circle: |

---

## M1: Hello World

> **Goal:** `main = putStrLn "Hello"` compiles and runs end-to-end.

### Epic [#4](https://github.com/adinapoli/rusholme/issues/4): Haskell Parser

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#22](https://github.com/adinapoli/rusholme/issues/22) | Research: Parser technique decision (tree-sitter vs Alex/Happy vs hand-written) | — | :green_circle: |
| [#23](https://github.com/adinapoli/rusholme/issues/23) | Define lexer token types for Haskell | [#22](https://github.com/adinapoli/rusholme/issues/22) | :green_circle: |
| [#24](https://github.com/adinapoli/rusholme/issues/24) | Implement Unicode character classification | — | :green_circle: |
| [#224](https://github.com/adinapoli/rusholme/issues/224) | lexer: evaluate and adopt uucode for Unicode character classification | [#24](https://github.com/adinapoli/rusholme/issues/24) | :white_circle: |
| [#283](https://github.com/adinapoli/rusholme/issues/283) | Research: Evaluate ziglyph for Unicode text processing | [#24](https://github.com/adinapoli/rusholme/issues/24) | :white_circle: |
| [#286](https://github.com/adinapoli/rusholme/issues/286) | Research: Evaluate zig-tree-sitter for parsing and LSP | — | :white_circle: |
| [#85](https://github.com/adinapoli/rusholme/issues/85) | Lexer: Numeric Literals | [#23](https://github.com/adinapoli/rusholme/issues/23), [#24](https://github.com/adinapoli/rusholme/issues/24) | :green_circle: |
| [#86](https://github.com/adinapoli/rusholme/issues/86) | Lexer: String and Character Literals | [#85](https://github.com/adinapoli/rusholme/issues/85) | :green_circle: |
| [#25](https://github.com/adinapoli/rusholme/issues/25) | Lexer: Identifiers, Keywords and Operators | [#85](https://github.com/adinapoli/rusholme/issues/85), [#86](https://github.com/adinapoli/rusholme/issues/86) | :green_circle: |
| [#26](https://github.com/adinapoli/rusholme/issues/26) | Implement full Haskell 2010 layout rule | [#25](https://github.com/adinapoli/rusholme/issues/25) | :green_circle: |
| [#27](https://github.com/adinapoli/rusholme/issues/27) | Define Haskell AST types (module, declarations, expressions, patterns, types) | [#17](https://github.com/adinapoli/rusholme/issues/17) | :green_circle: |
| [#28](https://github.com/adinapoli/rusholme/issues/28) | Implement AST pretty-printer for debugging and golden tests | [#27](https://github.com/adinapoli/rusholme/issues/27) | :green_circle: |
| [#87](https://github.com/adinapoli/rusholme/issues/87) | Parser: Infrastructure, Combinators and Error Recovery | [#26](https://github.com/adinapoli/rusholme/issues/26), [#19](https://github.com/adinapoli/rusholme/issues/19) | :green_circle: |
| [#29](https://github.com/adinapoli/rusholme/issues/29) | Implement parser: module header, imports, and top-level declarations | [#26](https://github.com/adinapoli/rusholme/issues/26), [#27](https://github.com/adinapoli/rusholme/issues/27) | :green_circle: |
| [#88](https://github.com/adinapoli/rusholme/issues/88) | Parser: Expression Precedence (Fixity-aware) | [#87](https://github.com/adinapoli/rusholme/issues/87), [#27](https://github.com/adinapoli/rusholme/issues/27) | :green_circle: |
| [#30](https://github.com/adinapoli/rusholme/issues/30) | Implement parser: expressions | [#29](https://github.com/adinapoli/rusholme/issues/29), [#88](https://github.com/adinapoli/rusholme/issues/88) | :green_circle: |
| [#31](https://github.com/adinapoli/rusholme/issues/31) | Implement parser: patterns | [#29](https://github.com/adinapoli/rusholme/issues/29) | :green_circle: |
| [#32](https://github.com/adinapoli/rusholme/issues/32) | Implement parser: type expressions | [#29](https://github.com/adinapoli/rusholme/issues/29) | :green_circle: |
| [#33](https://github.com/adinapoli/rusholme/issues/33) | Implement parser: class and instance declarations, deriving | [#29](https://github.com/adinapoli/rusholme/issues/29), [#32](https://github.com/adinapoli/rusholme/issues/32) | :green_circle: |
| [#133](https://github.com/adinapoli/rusholme/issues/133) | Implement parser: list literals | [#29](https://github.com/adinapoli/rusholme/issues/29) | :green_circle: |
| [#134](https://github.com/adinapoli/rusholme/issues/134) | Implement parser: tuple types and expressions | [#29](https://github.com/adinapoli/rusholme/issues/29) | :green_circle: |
| [#135](https://github.com/adinapoli/rusholme/issues/135) | Implement parser: record syntax | [#29](https://github.com/adinapoli/rusholme/issues/29) | :green_circle: |
| [#136](https://github.com/adinapoli/rusholme/issues/136) | Implement parser: list comprehensions | [#29](https://github.com/adinapoli/rusholme/issues/29), [#133](https://github.com/adinapoli/rusholme/issues/133) | :green_circle: |
| [#216](https://github.com/adinapoli/rusholme/issues/216) | ast: add LetQualifier variant to Qualifier for list comprehension let-bindings | [#136](https://github.com/adinapoli/rusholme/issues/136) | :green_circle: |
| [#137](https://github.com/adinapoli/rusholme/issues/137) | Implement parser: type operators | [#29](https://github.com/adinapoli/rusholme/issues/29), [#32](https://github.com/adinapoli/rusholme/issues/32) | :green_circle: |
| [#138](https://github.com/adinapoli/rusholme/issues/138) | Implement parser: bang patterns | [#29](https://github.com/adinapoli/rusholme/issues/29), [#31](https://github.com/adinapoli/rusholme/issues/31) | :green_circle: |
| [#139](https://github.com/adinapoli/rusholme/issues/139) | Implement parser: field selectors | [#29](https://github.com/adinapoli/rusholme/issues/29), [#135](https://github.com/adinapoli/rusholme/issues/135) | :green_circle: |
| [#140](https://github.com/adinapoli/rusholme/issues/140) | Implement parser: overloaded literals | [#29](https://github.com/adinapoli/rusholme/issues/29), [#32](https://github.com/adinapoli/rusholme/issues/32) | :green_circle: |
| [#192](https://github.com/adinapoli/rusholme/issues/192) | parser: implement arithmetic sequences ([e..], [e,e..], [e..e], [e,e..e]) | [#29](https://github.com/adinapoli/rusholme/issues/29), [#133](https://github.com/adinapoli/rusholme/issues/133) | :green_circle: |
| [#193](https://github.com/adinapoli/rusholme/issues/193) | lexer+parser: implement backtick infix operator syntax (`f`) | [#25](https://github.com/adinapoli/rusholme/issues/25), [#30](https://github.com/adinapoli/rusholme/issues/30) | :green_circle: |
| [#218](https://github.com/adinapoli/rusholme/issues/218) | Parser: backtick left sections require atomic LHS | [#193](https://github.com/adinapoli/rusholme/issues/193) | :green_circle: |
| [#194](https://github.com/adinapoli/rusholme/issues/194) | parser: implement let-without-in as a do-statement binding | [#30](https://github.com/adinapoli/rusholme/issues/30) | :green_circle: |
| [#195](https://github.com/adinapoli/rusholme/issues/195) | parser: implement superclass context in class declarations (class (Eq a) => ...) | [#33](https://github.com/adinapoli/rusholme/issues/33) | :green_circle: |
| [#196](https://github.com/adinapoli/rusholme/issues/196) | parser: implement as-patterns (x@pat) in case alternatives and function args | [#31](https://github.com/adinapoli/rusholme/issues/31) | :green_circle: |
| [#197](https://github.com/adinapoli/rusholme/issues/197) | parser: implement functional dependencies in class declarations (\| a -> b) | [#33](https://github.com/adinapoli/rusholme/issues/33) | :green_circle: |
| [#198](https://github.com/adinapoli/rusholme/issues/198) | parser: implement operator function definitions and type signatures ((\|>) x y = ...) | [#29](https://github.com/adinapoli/rusholme/issues/29), [#30](https://github.com/adinapoli/rusholme/issues/30) | :green_circle: |
| [#199](https://github.com/adinapoli/rusholme/issues/199) | parser: implement constrained and existential GADT constructors (forall / Class a =>) | [#29](https://github.com/adinapoli/rusholme/issues/29), [#32](https://github.com/adinapoli/rusholme/issues/32) | :green_circle: |
| [#200](https://github.com/adinapoli/rusholme/issues/200) | parser: implement multi-condition guards (\| g1, g2 = e) and pattern guards | [#30](https://github.com/adinapoli/rusholme/issues/30) | :green_circle: |
| [#201](https://github.com/adinapoli/rusholme/issues/201) | parser: fix negative float literal parsing (-3.14 fails with 'expected expression') | [#30](https://github.com/adinapoli/rusholme/issues/30) | :green_circle: |
| [#202](https://github.com/adinapoli/rusholme/issues/202) | parser: fix operator sections with consym operators ((p ++) fails) | [#30](https://github.com/adinapoli/rusholme/issues/30) | :green_circle: |
| [#203](https://github.com/adinapoli/rusholme/issues/203) | parser: fix where-clause after do-block (layout rule closes do context incorrectly) | [#26](https://github.com/adinapoli/rusholme/issues/26), [#30](https://github.com/adinapoli/rusholme/issues/30) | :green_circle: |
| [#204](https://github.com/adinapoli/rusholme/issues/204) | parser: implement default method implementations in class declarations | [#33](https://github.com/adinapoli/rusholme/issues/33) | :green_circle: |
| [#220](https://github.com/adinapoli/rusholme/issues/220) | ast/parser: class default methods only store first equation | [#204](https://github.com/adinapoli/rusholme/issues/204) | :green_circle: |
| [#205](https://github.com/adinapoli/rusholme/issues/205) | parser: implement record syntax in newtype declarations (depends on #135) | [#135](https://github.com/adinapoli/rusholme/issues/135) | :green_circle: |
| [#206](https://github.com/adinapoli/rusholme/issues/206) | parser: implement infix type constructors in data declaration heads (data a :+: b = ...) | [#29](https://github.com/adinapoli/rusholme/issues/29), [#137](https://github.com/adinapoli/rusholme/issues/137) | :green_circle: |
| [#207](https://github.com/adinapoli/rusholme/issues/207) | parser: layout rule too permissive — bad indentation accepted instead of rejected | [#26](https://github.com/adinapoli/rusholme/issues/26) | :green_circle: |
| [#230](https://github.com/adinapoli/rusholme/issues/230) | parser: fix guarded case alternatives (\| guard -> expr uses wrong arrow) | [#202](https://github.com/adinapoli/rusholme/issues/202) | :green_circle: |
| [#212](https://github.com/adinapoli/rusholme/issues/212) | lexer+ast: replace i64 integer literals with arbitrary-precision representation | [#85](https://github.com/adinapoli/rusholme/issues/85), [#27](https://github.com/adinapoli/rusholme/issues/27) | :white_circle: |
| [#232](https://github.com/adinapoli/rusholme/issues/232) | pattern guards: AST and parser incomplete for pat <- expr in guards | [#200](https://github.com/adinapoli/rusholme/issues/200) | :green_circle: |
| [#252](https://github.com/adinapoli/rusholme/issues/252) | parser: Support TypeApplications extension in expressions (e @Type) | [#30](https://github.com/adinapoli/rusholme/issues/30), [#32](https://github.com/adinapoli/rusholme/issues/32) | :green_circle: |
| [#250](https://github.com/adinapoli/rusholme/issues/250) | parser: support wildcard patterns in do notation bindings (completed via #252; VTT parser blocked by #254) | [#30](https://github.com/adinapoli/rusholme/issues/30), [#31](https://github.com/adinapoli/rusholme/issues/31), [#254](https://github.com/adinapoli/rusholme/issues/254) | :green_circle: |
| [#254](https://github.com/adinapoli/rusholme/issues/254) | lexer: string literal parsing fails when string contains keyword 'of' (resolved by quasiquotation fix) | [#86](https://github.com/adinapoli/rusholme/issues/86) | :green_circle: |
| [#255](https://github.com/adinapoli/rusholme/issues/255) | parser: support LANGUAGE pragmas ({-# LANGUAGE ... #-}) | [#29](https://github.com/adinapoli/rusholme/issues/29) | :green_circle: |
| [#256](https://github.com/adinapoli/rusholme/issues/256) | parser: support quasi-quotation syntax ([name\| ... \|]) | [#29](https://github.com/adinapoli/rusholme/issues/29) | :green_circle: |
| [#316](https://github.com/adinapoli/rusholme/issues/316) | Add validation for duplicate record field names in data types | [#135](https://github.com/adinapoli/rusholme/issues/135) | :green_circle: |
| [#444](https://github.com/adinapoli/rusholme/issues/444) | Refactor parseImportHeaders to eliminate redundant parsing | [#29](https://github.com/adinapoli/rusholme/issues/29) | :green_circle: |
| [#538](https://github.com/adinapoli/rusholme/issues/538) | Parser cannot handle `(-)` in export lists | [#29](https://github.com/adinapoli/rusholme/issues/29) | :green_circle: |
| [#539](https://github.com/adinapoli/rusholme/issues/539) | Parser cannot handle infix operator definitions with parenthesized patterns | [#29](https://github.com/adinapoli/rusholme/issues/29), [#31](https://github.com/adinapoli/rusholme/issues/31) | :green_circle: |
| [#540](https://github.com/adinapoli/rusholme/issues/540) | Parser cannot handle multiple consecutive parenthesized cons patterns | [#31](https://github.com/adinapoli/rusholme/issues/31) | :green_circle: |
| [#543](https://github.com/adinapoli/rusholme/issues/543) | Layout processor injects virtual tokens inside parenthesized contexts | [#26](https://github.com/adinapoli/rusholme/issues/26) | :green_circle: |
| [#736](https://github.com/adinapoli/rusholme/issues/736) | desugar: LeftSection / RightSection / Negate still emit placeholder Vars | [#149](https://github.com/adinapoli/rusholme/issues/149) | :green_circle: |
| [#737](https://github.com/adinapoli/rusholme/issues/737) | typechecker: remove dead LeftSection/RightSection/Negate arms after #736 | [#736](https://github.com/adinapoli/rusholme/issues/736) | :white_circle: |
| [#823](https://github.com/adinapoli/rusholme/issues/823) | parser: accept T(..) and T(C1, C2) constructor lists in import specs | — | :green_circle: |
| [#991](https://github.com/adinapoli/rusholme/issues/991) | frontend: validate import lists and parse class method sublists (C(m1,m2), invalid T(..), unexported names) | [#823](https://github.com/adinapoli/rusholme/issues/823) | :white_circle: |
| [#1002](https://github.com/adinapoli/rusholme/issues/1002) | parser: empty module body (`module M () where` with no declarations) fails to parse | — | :green_circle: |
| [#1021](https://github.com/adinapoli/rusholme/issues/1021) | pretty-printer: non-ASCII string literals escape raw UTF-8 bytes, breaking round-trip | — | :white_circle: |
| [#1024](https://github.com/adinapoli/rusholme/issues/1024) | parser/renamer: infix data constructor declarations (`data Size = Int :+: Int`) are not resolved | — | :white_circle: |
| [#1025](https://github.com/adinapoli/rusholme/issues/1025) | pretty-printer: drops parentheses around operator names in import/export specs | — | :white_circle: |


### CLI

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#142](https://github.com/adinapoli/rusholme/issues/142) | Implement rhc CLI with parse subcommand | [#28](https://github.com/adinapoli/rusholme/issues/28), [#33](https://github.com/adinapoli/rusholme/issues/33), [#20](https://github.com/adinapoli/rusholme/issues/20) | :green_circle: |
| [#144](https://github.com/adinapoli/rusholme/issues/144) | Syntax highlighting for pretty-printed AST output | [#142](https://github.com/adinapoli/rusholme/issues/142) | :green_circle: |
| [#145](https://github.com/adinapoli/rusholme/issues/145) | Shell completion (bash/zsh/fish) for rhc CLI | [#142](https://github.com/adinapoli/rusholme/issues/142) | :white_circle: |
| [#1000](https://github.com/adinapoli/rusholme/issues/1000) | rhc build: parse error in an imported module is lost, falls through to linker undefined reference to main | — | :white_circle: |
| [#1022](https://github.com/adinapoli/rusholme/issues/1022) | cli: diagnostics render ANSI ignoring --no-color/NO_COLOR/--color policy | [#144](https://github.com/adinapoli/rusholme/issues/144) | :white_circle: |

### Research: Cross-cutting Decisions

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#68](https://github.com/adinapoli/rusholme/issues/68) | Research: Name uniqueness strategy (De Bruijn vs Unique supply vs hybrid) | — | :green_circle: |
| [#289](https://github.com/adinapoli/rusholme/issues/289) | Research: Study Aro C compiler for LLVM and diagnostic patterns | — | :white_circle: |
| [#293](https://github.com/adinapoli/rusholme/issues/293) | Research: Evaluate string libraries (zig-string, zigstr) for compiler use | — | :white_circle: |
| [#69](https://github.com/adinapoli/rusholme/issues/69) | Implement chosen name uniqueness mechanism | [#68](https://github.com/adinapoli/rusholme/issues/68) | :green_circle: |
| [#66](https://github.com/adinapoli/rusholme/issues/66) | Research: Calling convention (eval/apply vs push/enter vs CPS) | — | :green_circle: |
| [#67](https://github.com/adinapoli/rusholme/issues/67) | Implement chosen calling convention in runtime and codegen | [#66](https://github.com/adinapoli/rusholme/issues/66), [#54](https://github.com/adinapoli/rusholme/issues/54) | :white_circle: |
| [#277](https://github.com/adinapoli/rusholme/issues/277) | Research: Thunk representation for Rusholme's runtime | [#66](https://github.com/adinapoli/rusholme/issues/66) | :green_circle: |

### Epic [#154](https://github.com/adinapoli/rusholme/issues/154): Typechecker, Renamer & Desugarer (AST → Core)

> Architecture decision: **bidirectional typechecking + constraint-based elaboration**.
> See `docs/decisions/005-typechecking-approach.md`.

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#148](https://github.com/adinapoli/rusholme/issues/148) | Research: Typechecking approach (bidirectional TC + constraint elaboration) | — | :green_circle: |
| [#149](https://github.com/adinapoli/rusholme/issues/149) | Implement Renamer: resolve AST names to unique Names and check scope | [#27](https://github.com/adinapoli/rusholme/issues/27), [#69](https://github.com/adinapoli/rusholme/issues/69) | :green_circle: |
| [#150](https://github.com/adinapoli/rusholme/issues/150) | Define HType: internal typechecker type with unification metavariables | [#34](https://github.com/adinapoli/rusholme/issues/34) | :green_circle: |
| [#151](https://github.com/adinapoli/rusholme/issues/151) | Implement Robinson unification with occurs check over HType | [#150](https://github.com/adinapoli/rusholme/issues/150) | :green_circle: |
| [#152](https://github.com/adinapoli/rusholme/issues/152) | Implement TyEnv: scoped type environment for the typechecker | [#150](https://github.com/adinapoli/rusholme/issues/150) | :green_circle: |
| [#153](https://github.com/adinapoli/rusholme/issues/153) | Implement Constraint Solver: equality constraints and substitution | [#151](https://github.com/adinapoli/rusholme/issues/151) | :green_circle: |
| [#160](https://github.com/adinapoli/rusholme/issues/160) | TyEnv: migrate lookup key from base name string to unique ID after renamer | [#149](https://github.com/adinapoli/rusholme/issues/149), [#152](https://github.com/adinapoli/rusholme/issues/152) | :green_circle: |
| [#161](https://github.com/adinapoli/rusholme/issues/161) | TyEnv: wire initBuiltins into renamer known-key table for stable Name values | [#149](https://github.com/adinapoli/rusholme/issues/149), [#160](https://github.com/adinapoli/rusholme/issues/160) | :green_circle: |
| [#163](https://github.com/adinapoli/rusholme/issues/163) | Proper HType pretty-printer for diagnostic messages | [#153](https://github.com/adinapoli/rusholme/issues/153) | :green_circle: |
| [#165](https://github.com/adinapoli/rusholme/issues/165) | Structured TypeError payload in Diagnostic (replace stringly-typed messages) | [#153](https://github.com/adinapoli/rusholme/issues/153), [#163](https://github.com/adinapoli/rusholme/issues/163) | :green_circle: |
| [#166](https://github.com/adinapoli/rusholme/issues/166) | Add SourceSpan to ast.Pattern.Var to eliminate synthetic spans in renamer | [#149](https://github.com/adinapoli/rusholme/issues/149) | :green_circle: |
| [#167](https://github.com/adinapoli/rusholme/issues/167) | Stable Unique values for built-in names across compilation units | [#149](https://github.com/adinapoli/rusholme/issues/149), [#161](https://github.com/adinapoli/rusholme/issues/161) | :green_circle: |
| [#36](https://github.com/adinapoli/rusholme/issues/36) | Implement bidirectional typechecker (synth + check modes) | [#149](https://github.com/adinapoli/rusholme/issues/149), [#150](https://github.com/adinapoli/rusholme/issues/150), [#152](https://github.com/adinapoli/rusholme/issues/152) | :green_circle: |
| [#174](https://github.com/adinapoli/rusholme/issues/174) | typechecker: generalisePtr passes empty env_types, risking over-generalisation | [#36](https://github.com/adinapoli/rusholme/issues/36) | :green_circle: |
| [#175](https://github.com/adinapoli/rusholme/issues/175) | typechecker: type signatures are ignored during inference | [#36](https://github.com/adinapoli/rusholme/issues/36) | :green_circle: |
| [#176](https://github.com/adinapoli/rusholme/issues/176) | typechecker: do-notation inference is hard-coded to IO, not generic Monad | [#36](https://github.com/adinapoli/rusholme/issues/36), [#37](https://github.com/adinapoli/rusholme/issues/37) | :green_circle: |
| [#183](https://github.com/adinapoli/rusholme/issues/183) | typechecker: let-binding type signatures are ignored | [#175](https://github.com/adinapoli/rusholme/issues/175) | :green_circle: |
| [#263](https://github.com/adinapoli/rusholme/issues/263) | typechecker: mutually recursive let-bindings with type signatures not fully supported | [#183](https://github.com/adinapoli/rusholme/issues/183) | :green_circle: |
| [#184](https://github.com/adinapoli/rusholme/issues/184) | typechecker: bidirectional signature checking for rank-N polymorphism | [#175](https://github.com/adinapoli/rusholme/issues/175) | :green_circle: |
| [#236](https://github.com/adinapoli/rusholme/issues/236) | typechecker: errors lack source file name and spans - shows '<unknown>:0:0-0' | [#184](https://github.com/adinapoli/rusholme/issues/184) | :green_circle: |
| [#248](https://github.com/adinapoli/rusholme/issues/248) | typechecker: Improve diagnostics for cycle detection panics | [#184](https://github.com/adinapoli/rusholme/issues/184) | :green_circle: |
| [#177](https://github.com/adinapoli/rusholme/issues/177) | typechecker: astTypeToHType incomplete — App, Paren, Forall, n-tuples not handled | [#36](https://github.com/adinapoli/rusholme/issues/36) | :green_circle: |
| [#304](https://github.com/adinapoli/rusholme/issues/304) | Unifier: fix rigid type (skolem) unification | [#36](https://github.com/adinapoli/rusholme/issues/36) | :green_circle: |
| [#37](https://github.com/adinapoli/rusholme/issues/37) | Implement type class resolution and dictionary passing | [#36](https://github.com/adinapoli/rusholme/issues/36), [#153](https://github.com/adinapoli/rusholme/issues/153) | :green_circle: |
| [#38](https://github.com/adinapoli/rusholme/issues/38) | Implement desugarer / elaborator (typed AST → Core IR) | [#36](https://github.com/adinapoli/rusholme/issues/36), [#153](https://github.com/adinapoli/rusholme/issues/153) | :green_circle: |
| [#541](https://github.com/adinapoli/rusholme/issues/541) | User-defined operators not resolved when used in expressions | [#149](https://github.com/adinapoli/rusholme/issues/149) | :green_circle: |
| [#664](https://github.com/adinapoli/rusholme/issues/664) | Lambda lifter: recursive where helpers and multi-binding where clauses not fully supported | [#623](https://github.com/adinapoli/rusholme/issues/623) | :white_circle: |
| [#909](https://github.com/adinapoli/rusholme/issues/909) | Overloaded integer literal patterns (match via fromInteger + Eq) | [#140](https://github.com/adinapoli/rusholme/issues/140) | :white_circle: |
| [#910](https://github.com/adinapoli/rusholme/issues/910) | Overloaded floating-point literals via fromRational | [#140](https://github.com/adinapoli/rusholme/issues/140) | :white_circle: |
| [#911](https://github.com/adinapoli/rusholme/issues/911) | Golden harness cannot typecheck expression-position numeric literals | — | :white_circle: |
| [#912](https://github.com/adinapoli/rusholme/issues/912) | NoImplicitPrelude modules cannot use overloaded literals via custom fromInteger | [#140](https://github.com/adinapoli/rusholme/issues/140) | :white_circle: |
| [#992](https://github.com/adinapoli/rusholme/issues/992) | frontend: resolve type/class names in signatures against import-filtered scope and diagnose out-of-scope names | [#823](https://github.com/adinapoli/rusholme/issues/823) | :white_circle: |
| [#1003](https://github.com/adinapoli/rusholme/issues/1003) | typechecker: local where/let PatBind type signatures are ignored | [#183](https://github.com/adinapoli/rusholme/issues/183) | :white_circle: |
| [#1017](https://github.com/adinapoli/rusholme/issues/1017) | typechecker: let-binding of a polymorphic-argument application over-generalises under a signature | — | :white_circle: |
| [#1018](https://github.com/adinapoli/rusholme/issues/1018) | compiler: honour bang patterns as strictness annotations | — | :white_circle: |

### Epic [#5](https://github.com/adinapoli/rusholme/issues/5): Core IR (System F_C)

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#34](https://github.com/adinapoli/rusholme/issues/34) | Define Core IR types (System F_C expressions, binders, types) | [#69](https://github.com/adinapoli/rusholme/issues/69) | :green_circle: |
| [#35](https://github.com/adinapoli/rusholme/issues/35) | Implement Core IR pretty-printer | [#34](https://github.com/adinapoli/rusholme/issues/34) | :green_circle: |
| [#39](https://github.com/adinapoli/rusholme/issues/39) | Implement Core lint (type-check Core IR for internal consistency) | [#34](https://github.com/adinapoli/rusholme/issues/34) | :green_circle: |
| [#298](https://github.com/adinapoli/rusholme/issues/298) | core: fix binding emission for sc003_data_types.hs (0 bindings emitted) | [#38](https://github.com/adinapoli/rusholme/issues/38) | :green_circle: |
| [#302](https://github.com/adinapoli/rusholme/issues/302) | core: fix lint for sc004 (record syntax validation) | [#39](https://github.com/adinapoli/rusholme/issues/39) | :green_circle: |
| [#307](https://github.com/adinapoli/rusholme/issues/307) | core: fix sc004_record_syntax renamer bug (triggered by record functions) | [#302](https://github.com/adinapoli/rusholme/issues/302) | :green_circle: |
| [#310](https://github.com/adinapoli/rusholme/issues/310) | core: fix record function recognition in sc004_record_syntax.hs | [#307](https://github.com/adinapoli/rusholme/issues/307) | :green_circle: |
| [#349](https://github.com/adinapoli/rusholme/issues/349) | core: desugarer panics on unsolved metavariables in HType.toCore | [#38](https://github.com/adinapoli/rusholme/issues/38) | :green_circle: |
| [#350](https://github.com/adinapoli/rusholme/issues/350) | core: multi-equation function definitions treated as duplicates | [#38](https://github.com/adinapoli/rusholme/issues/38) | :green_circle: |
| [#351](https://github.com/adinapoli/rusholme/issues/351) | core: custom ADT type unification failures | [#38](https://github.com/adinapoli/rusholme/issues/38) | :green_circle: |
| [#359](https://github.com/adinapoli/rusholme/issues/359) | core: sc017_string_char_literals.hs doesn't pass the core desugaring | [#38](https://github.com/adinapoli/rusholme/issues/38) | :green_circle: |
| [#361](https://github.com/adinapoli/rusholme/issues/361) | Implement remaining RExpr variants in desugarer | [#359](https://github.com/adinapoli/rusholme/issues/359) | :green_circle: |
| [#407](https://github.com/adinapoli/rusholme/issues/407) | Multiple equations not accepted (renamer Prelude shadowing + desugar InfixApp crash) | [#38](https://github.com/adinapoli/rusholme/issues/38) | :green_circle: |
| [#376](https://github.com/adinapoli/rusholme/issues/376) | Tier 1: Simple match compiler (variable, literal, wildcard, single constructor patterns) | [#407](https://github.com/adinapoli/rusholme/issues/407) | :green_circle: |
| [#377](https://github.com/adinapoli/rusholme/issues/377) | Tier 2: Match compiler for nested/complex patterns (nested constructors, as-patterns, tuples, infix cons) | [#376](https://github.com/adinapoli/rusholme/issues/376) | :green_circle: |
| [#417](https://github.com/adinapoli/rusholme/issues/417) | Desugar guarded equations in pattern match compiler | [#377](https://github.com/adinapoli/rusholme/issues/377) | :green_circle: |
| [#418](https://github.com/adinapoli/rusholme/issues/418) | Desugar list patterns in match compiler | [#377](https://github.com/adinapoli/rusholme/issues/377) | :green_circle: |
| [#378](https://github.com/adinapoli/rusholme/issues/378) | Tier 3: Optimal decision trees with exhaustiveness/redundancy checking | [#377](https://github.com/adinapoli/rusholme/issues/377) | :green_circle: |
| [#297](https://github.com/adinapoli/rusholme/issues/297) | Compare Core IR emitted by GHC vs Rusholme | [#38](https://github.com/adinapoli/rusholme/issues/38) | :white_circle: |
| [#309](https://github.com/adinapoli/rusholme/issues/309) | Implement list comprehension (ListComp) support | [#38](https://github.com/adinapoli/rusholme/issues/38) | :green_circle: |
| [#679](https://github.com/adinapoli/rusholme/issues/679) | Implement `deriving` mechanism for stock classes (`Eq`, `Ord`, `Show`, `Bounded`, `Enum`) and newtype strategy | [#33](https://github.com/adinapoli/rusholme/issues/33), [#530](https://github.com/adinapoli/rusholme/issues/530) | :green_circle: |
| [#680](https://github.com/adinapoli/rusholme/issues/680) | Implement `deriving Generic` / `Generic1` and `GHC.Generics` compatibility module | [#679](https://github.com/adinapoli/rusholme/issues/679), [#655](https://github.com/adinapoli/rusholme/issues/655) | :white_circle: |
| [#705](https://github.com/adinapoli/rusholme/issues/705) | Implement newtype deriving strategy via coerce (H2010 §11.2) | [#679](https://github.com/adinapoli/rusholme/issues/679) | :white_circle: |
| [#714](https://github.com/adinapoli/rusholme/issues/714) | Enum deriving: switch enumFromThen/enumFromThenTo from explicit case-match to recursive approach | [#679](https://github.com/adinapoli/rusholme/issues/679) | :white_circle: |
| [#772](https://github.com/adinapoli/rusholme/issues/772) | Exhaustiveness checking: cross-module constructor signatures | [#378](https://github.com/adinapoli/rusholme/issues/378) | :white_circle: |
| [#773](https://github.com/adinapoli/rusholme/issues/773) | Pattern match: compile to optimal decision trees (Maranget §3-5) | [#378](https://github.com/adinapoli/rusholme/issues/378) | :white_circle: |
| [#804](https://github.com/adinapoli/rusholme/issues/804) | core: always-inline Prelude primop wrappers | — | :white_circle: |
| [#818](https://github.com/adinapoli/rusholme/issues/818) | simplify.zig: decision-tree style known-constructor case elimination | — | :white_circle: |
| [#861](https://github.com/adinapoli/rusholme/issues/861) | Refutable let/where pattern bindings fall through on mismatch (error-in-let-RHS not linked) | — | :white_circle: |
| [#1007](https://github.com/adinapoli/rusholme/issues/1007) | desugar: list-comprehension generator with inline type-annotated list literal panics (bestExprSpan unreachable) | — | :white_circle: |

### Epic [#6](https://github.com/adinapoli/rusholme/issues/6): GRIN IR and Core→GRIN Translation

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#43](https://github.com/adinapoli/rusholme/issues/43) | Implement Core to GRIN translation | [#314](https://github.com/adinapoli/rusholme/issues/314), [#315](https://github.com/adinapoli/rusholme/issues/315), [#317](https://github.com/adinapoli/rusholme/issues/317) | :green_circle: |
| [#40](https://github.com/adinapoli/rusholme/issues/40) | Define GRIN IR types (Modern GRIN dialect) | [#69](https://github.com/adinapoli/rusholme/issues/69) | :green_circle: |
| [#41](https://github.com/adinapoli/rusholme/issues/41) | Implement GRIN IR pretty-printer | [#40](https://github.com/adinapoli/rusholme/issues/40) | :green_circle: |
| [#42](https://github.com/adinapoli/rusholme/issues/42) | Research: Core to GRIN translation strategy | [#34](https://github.com/adinapoli/rusholme/issues/34), [#40](https://github.com/adinapoli/rusholme/issues/40) | :green_circle: |
| [#313](https://github.com/adinapoli/rusholme/issues/313) | Implement lambda lifting pass on Core IR | [#42](https://github.com/adinapoli/rusholme/issues/42) | :green_circle: |
| [#314](https://github.com/adinapoli/rusholme/issues/314) | Implement Core to GRIN translation for simple expressions | [#313](https://github.com/adinapoli/rusholme/issues/313), [#41](https://github.com/adinapoli/rusholme/issues/41), [#42](https://github.com/adinapoli/rusholme/issues/42) | :green_circle: |
| [#315](https://github.com/adinapoli/rusholme/issues/315) | Generate whole-program eval and apply functions for GRIN | [#314](https://github.com/adinapoli/rusholme/issues/314) | :green_circle: |
| [#317](https://github.com/adinapoli/rusholme/issues/317) | Handle partial application and over-application in Core→GRIN | [#314](https://github.com/adinapoli/rusholme/issues/314), [#315](https://github.com/adinapoli/rusholme/issues/315) | :green_circle: |
| [#347](https://github.com/adinapoli/rusholme/issues/347) | Implement proper backpatching for recursive let bindings in GRIN translator | [#314](https://github.com/adinapoli/rusholme/issues/314) | :green_circle: |
| [#747](https://github.com/adinapoli/rusholme/issues/747) | Multi-binding `let` (incl. let-qualifier) miscompiles/segfaults | [#149](https://github.com/adinapoli/rusholme/issues/149), [#347](https://github.com/adinapoli/rusholme/issues/347) | :green_circle: |
| [#753](https://github.com/adinapoli/rusholme/issues/753) | Rec lowering: backpatch chain runs in source order, not dependency order | [#347](https://github.com/adinapoli/rusholme/issues/347), [#747](https://github.com/adinapoli/rusholme/issues/747) | :green_circle: |
| [#732](https://github.com/adinapoli/rusholme/issues/732) | Research: GRIN-level eval/apply vs inline LLVM eval loop (sub-issue of #520) | — | :white_circle: |
| [#770](https://github.com/adinapoli/rusholme/issues/770) | Constructor wrappers (#386): verify/implement interpreter & REPL path | [#386](https://github.com/adinapoli/rusholme/issues/386) | :white_circle: |

### Epic: PrimOps and Runtime System (Decision #0001)

> Architecture: ~15-30 PrimOps form the contract between compiler and RTS.
> Prelude functions are implemented in Haskell, calling down to PrimOps.
> See `docs/decisions/0001-primops-and-rts-architecture.md`.

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#330](https://github.com/adinapoli/rusholme/issues/330) | Define PrimOps and implement GRIN evaluator dispatch | [#40](https://github.com/adinapoli/rusholme/issues/40) | :green_circle: |
| [#325](https://github.com/adinapoli/rusholme/issues/325) | Implement token-passing IO for lazy semantics | [#330](https://github.com/adinapoli/rusholme/issues/330) | :white_circle: |
| [#326](https://github.com/adinapoli/rusholme/issues/326) | Implement exception handling in the RTS | [#330](https://github.com/adinapoli/rusholme/issues/330) | :white_circle: |
| [#327](https://github.com/adinapoli/rusholme/issues/327) | Integrate GC with PrimOp allocations | [#330](https://github.com/adinapoli/rusholme/issues/330), [#70](https://github.com/adinapoli/rusholme/issues/70) | :green_circle: |
| [#328](https://github.com/adinapoli/rusholme/issues/328) | Add runtime stack traces for PrimOp failures | [#330](https://github.com/adinapoli/rusholme/issues/330) | :white_circle: |
| [#329](https://github.com/adinapoli/rusholme/issues/329) | Support concurrent/parallel IO in the RTS | [#326](https://github.com/adinapoli/rusholme/issues/326) | :white_circle: |
| [#341](https://github.com/adinapoli/rusholme/issues/341) | Add PrimOp type signatures to typechecker | [#330](https://github.com/adinapoli/rusholme/issues/330) | :white_circle: |
| [#342](https://github.com/adinapoli/rusholme/issues/342) | Shrink known.zig to PrimOp names only | [#330](https://github.com/adinapoli/rusholme/issues/330) | :white_circle: |
| [#343](https://github.com/adinapoli/rusholme/issues/343) | Implement heap operation PrimOps (MutVar) | [#330](https://github.com/adinapoli/rusholme/issues/330) | :white_circle: |
| [#344](https://github.com/adinapoli/rusholme/issues/344) | Implement FFI bridge (ccall PrimOp) | [#330](https://github.com/adinapoli/rusholme/issues/330) | :white_circle: |
| [#387](https://github.com/adinapoli/rusholme/issues/387) | Implement proper write() for runtime IO primitives | [#330](https://github.com/adinapoli/rusholme/issues/330) | :green_circle: |
| [#542](https://github.com/adinapoli/rusholme/issues/542) | Add missing RTS implementations for neg_Int, abs_Int, quot_Int, rem_Int | [#330](https://github.com/adinapoli/rusholme/issues/330) | :green_circle: |
| [#768](https://github.com/adinapoli/rusholme/issues/768) | ccall: dispatch RTS symbols on the interpreter/JIT path | [#536](https://github.com/adinapoli/rusholme/issues/536) | :white_circle: |
| [#996](https://github.com/adinapoli/rusholme/issues/996) | backend: clean up legacy div#/mod#/quot#/rem# primop aliases and stale #534 comment | [#976](https://github.com/adinapoli/rusholme/issues/976) | :white_circle: |
| [#999](https://github.com/adinapoli/rusholme/issues/999) | rts: runtime errors are stringly-typed via rts_error (no structured error channel) | [#976](https://github.com/adinapoli/rusholme/issues/976) | :white_circle: |

### Epic [#280](https://github.com/adinapoli/rusholme/issues/280): Rusholme Run-Time System (RTS)

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#280](https://github.com/adinapoli/rusholme/issues/280) | Epic: Rusholme Run-Time System (RTS) | — | :white_circle: |
| [#284](https://github.com/adinapoli/rusholme/issues/284) | Research: Study zig-gc as reference for Immix GC implementation | — | :green_circle: |
| [#294](https://github.com/adinapoli/rusholme/issues/294) | Research: Evaluate libvaxis TUI library for future REPL | — | :green_circle: |

### Epic [#8](https://github.com/adinapoli/rusholme/issues/8): Tree-Walking Interpreter

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#318](https://github.com/adinapoli/rusholme/issues/318) | Implement GRIN evaluator state: heap, environment, and function table | [#40](https://github.com/adinapoli/rusholme/issues/40) | :green_circle: |
| [#319](https://github.com/adinapoli/rusholme/issues/319) | Implement GRIN evaluator for simple expressions (Return, Store, Fetch, Update, Bind) | [#318](https://github.com/adinapoli/rusholme/issues/318) | :green_circle: |
| [#320](https://github.com/adinapoli/rusholme/issues/320) | Implement GRIN evaluator for App and Case expressions | [#319](https://github.com/adinapoli/rusholme/issues/319) | :green_circle: |
| [#51](https://github.com/adinapoli/rusholme/issues/51) | Implement basic IO primitives for the interpreter (putStrLn, getLine) | [#320](https://github.com/adinapoli/rusholme/issues/320), [#330](https://github.com/adinapoli/rusholme/issues/330) | :green_circle: |
| [#52](https://github.com/adinapoli/rusholme/issues/52) | Implement arithmetic and comparison primitives for the interpreter | [#320](https://github.com/adinapoli/rusholme/issues/320), [#330](https://github.com/adinapoli/rusholme/issues/330) | :green_circle: |
| [#321](https://github.com/adinapoli/rusholme/issues/321) | End-to-end integration test: main = putStrLn "Hello" through GRIN evaluator | [#320](https://github.com/adinapoli/rusholme/issues/320), [#315](https://github.com/adinapoli/rusholme/issues/315), [#314](https://github.com/adinapoli/rusholme/issues/314), [#51](https://github.com/adinapoli/rusholme/issues/51) | :green_circle: |

### Epic [#9](https://github.com/adinapoli/rusholme/issues/9): LLVM Backend and Zig Runtime

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#53](https://github.com/adinapoli/rusholme/issues/53) | Set up LLVM C API bindings in Zig | — | :green_circle: |
| [#54](https://github.com/adinapoli/rusholme/issues/54) | Implement LLVM codegen skeleton (module, function defs, entry point) | [#53](https://github.com/adinapoli/rusholme/issues/53), [#40](https://github.com/adinapoli/rusholme/issues/40) | :green_circle: |
| [#55](https://github.com/adinapoli/rusholme/issues/55) | Implement LLVM codegen for GRIN expressions (store/fetch/update/case/app) | [#54](https://github.com/adinapoli/rusholme/issues/54) | :green_circle: |
| [#56](https://github.com/adinapoli/rusholme/issues/56) | Implement Zig runtime (heap allocator, thunk evaluator, entry point) | [#53](https://github.com/adinapoli/rusholme/issues/53) | :green_circle: |
| [#57](https://github.com/adinapoli/rusholme/issues/57) | Implement end-to-end: LLVM compile + link with Zig runtime + produce executable | [#55](https://github.com/adinapoli/rusholme/issues/55), [#56](https://github.com/adinapoli/rusholme/issues/56) | :green_circle: |
| [#384](https://github.com/adinapoli/rusholme/issues/384) | Implement rts_eval Ind-following for GRIN runtime | [#56](https://github.com/adinapoli/rusholme/issues/56) | :green_circle: |
| [#385](https://github.com/adinapoli/rusholme/issues/385) | Implement proper heap node field storage for GRIN values | [#56](https://github.com/adinapoli/rusholme/issues/56) | :green_circle: |
| [#422](https://github.com/adinapoli/rusholme/issues/422) | rts: unify LLVM codegen node layout with Zig RTS node layout | [#385](https://github.com/adinapoli/rusholme/issues/385) | :green_circle: |
| [#386](https://github.com/adinapoli/rusholme/issues/386) | Implement runtime closure support | [#56](https://github.com/adinapoli/rusholme/issues/56) | :green_circle: |
| [#390](https://github.com/adinapoli/rusholme/issues/390) | LLVM codegen: translate remaining GRIN expression types (Bind, Case, Store, Fetch, Update, Return) | [#55](https://github.com/adinapoli/rusholme/issues/55) | :green_circle: |
| [#391](https://github.com/adinapoli/rusholme/issues/391) | LLVM codegen: expand PrimOpMapping and support multi-arg calls | [#55](https://github.com/adinapoli/rusholme/issues/55) | :green_circle: |
| [#392](https://github.com/adinapoli/rusholme/issues/392) | LLVM codegen: translate function parameters in GRIN defs | [#55](https://github.com/adinapoli/rusholme/issues/55) | :green_circle: |
| [#410](https://github.com/adinapoli/rusholme/issues/410) | backend: nullary constructors not handled in GRIN→LLVM codegen (Val.Var lookup fails) | [#55](https://github.com/adinapoli/rusholme/issues/55) | :green_circle: |
| [#425](https://github.com/adinapoli/rusholme/issues/425) | Fix GRIN→LLVM codegen for programs with ADTs and higher-order functions | [#410](https://github.com/adinapoli/rusholme/issues/410) | :green_circle: |
| [#447](https://github.com/adinapoli/rusholme/issues/447) | LLVM backend: undefined reference to RTS functions during linking | [#57](https://github.com/adinapoli/rusholme/issues/57) | :green_circle: |
| [#381](https://github.com/adinapoli/rusholme/issues/381) | Epic: GRIN to LLVM Translation - Compiler Path to M1 | [#55](https://github.com/adinapoli/rusholme/issues/55) | :white_circle: |
| [#396](https://github.com/adinapoli/rusholme/issues/396) | Research: Zig LLVM bitcode compatibility with llvm-link | [#57](https://github.com/adinapoli/rusholme/issues/57) | :white_circle: |
| [#572](https://github.com/adinapoli/rusholme/issues/572) | Implement tuple codegen in GRIN-to-LLVM backend | [#381](https://github.com/adinapoli/rusholme/issues/381) | :green_circle: |
| [#846](https://github.com/adinapoli/rusholme/issues/846) | Wire tuples of arity 3..7 end-to-end (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#572](https://github.com/adinapoli/rusholme/issues/572) | :green_circle: |
| [#850](https://github.com/adinapoli/rusholme/issues/850) | Renamer drops newtype declarations — lower to single-constructor data (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#853](https://github.com/adinapoli/rusholme/issues/853) | Synthesise record field selector function bodies (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#855](https://github.com/adinapoli/rusholme/issues/855) | Desugar record construction into positional constructor application (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#857](https://github.com/adinapoli/rusholme/issues/857) | Desugar record patterns into positional constructor patterns (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#855](https://github.com/adinapoli/rusholme/issues/855) | :green_circle: |
| [#859](https://github.com/adinapoli/rusholme/issues/859) | Desugar record update into a field-copying case (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#855](https://github.com/adinapoli/rusholme/issues/855) | :green_circle: |
| [#865](https://github.com/adinapoli/rusholme/issues/865) | Lift backend 8-argument cap to support tuples (and functions) of arity 8..62 (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#848](https://github.com/adinapoli/rusholme/issues/848) | :green_circle: |
| [#872](https://github.com/adinapoli/rusholme/issues/872) | Support `{-# OVERLAPPING #-}` / `{-# OVERLAPS #-}` instance pragmas (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#873](https://github.com/adinapoli/rusholme/issues/873) | Support overlapping instances with bare type-variable catch-all heads in codegen (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#872](https://github.com/adinapoli/rusholme/issues/872) | :green_circle: |
| [#875](https://github.com/adinapoli/rusholme/issues/875) | Thread dictionaries for signature-less generalised bindings (numeric-tower prerequisite, epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#877](https://github.com/adinapoli/rusholme/issues/877) | Infer class default/instance method bodies so foreign class-method dictionaries resolve (numeric-tower prerequisite, epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#879](https://github.com/adinapoli/rusholme/issues/879) | Introduce `Num` type class with `instance Num Int` (numeric tower, epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#875](https://github.com/adinapoli/rusholme/issues/875), [#877](https://github.com/adinapoli/rusholme/issues/877) | :green_circle: |
| [#880](https://github.com/adinapoli/rusholme/issues/880) | Add `instance Num Double` and floating-point arithmetic primops (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#879](https://github.com/adinapoli/rusholme/issues/879) | :green_circle: |
| [#881](https://github.com/adinapoli/rusholme/issues/881) | Instance dictionary CAFs cannot forward-reference later-declared instances (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#883](https://github.com/adinapoli/rusholme/issues/883) | Add `instance Show Double` (render floating-point values) (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#880](https://github.com/adinapoli/rusholme/issues/880) | :green_circle: |
| [#884](https://github.com/adinapoli/rusholme/issues/884) | Reconcile boxed-value vs unboxed-f64-field representation for `Double` in ADT fields (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#880](https://github.com/adinapoli/rusholme/issues/880) | :green_circle: |
| [#887](https://github.com/adinapoli/rusholme/issues/887) | Add `Fractional` class and `instance Fractional Double` (floating division) (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#880](https://github.com/adinapoli/rusholme/issues/880) | :green_circle: |
| [#889](https://github.com/adinapoli/rusholme/issues/889) | Consume superclass contexts: entailment, dictionary extraction, and H2010 class hierarchy in GHC.Base (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#887](https://github.com/adinapoli/rusholme/issues/887) | :green_circle: |
| [#891](https://github.com/adinapoli/rusholme/issues/891) | Do-block let-bound ADT value panics the desugarer: 'Variable not found in type definitions' (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#895](https://github.com/adinapoli/rusholme/issues/895) | Add `Floating` class and `instance Floating Double` (transcendental primops via libm) (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#887](https://github.com/adinapoli/rusholme/issues/887) | :green_circle: |
| [#898](https://github.com/adinapoli/rusholme/issues/898) | Thread superclass dictionaries into class default-method bodies (unblocks `asinh`/`acosh`/`atanh`) (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#889](https://github.com/adinapoli/rusholme/issues/889) | :green_circle: |
| [#901](https://github.com/adinapoli/rusholme/issues/901) | Backend: case-block cache re-entry uses non-dominating pre-forced scrutinee — silent wrong code for multi-equation constructor patterns | — | :green_circle: |
| [#907](https://github.com/adinapoli/rusholme/issues/907) | Shared-case cache key misses non-scrutinee forced vars → non-dominating IR | [#901](https://github.com/adinapoli/rusholme/issues/901) | :green_circle: |
| [#904](https://github.com/adinapoli/rusholme/issues/904) | Rewrite `asinh`/`acosh`/`atanh` default bodies with integer literals once `fromInteger` lands | [#898](https://github.com/adinapoli/rusholme/issues/898), [#140](https://github.com/adinapoli/rusholme/issues/140), [#212](https://github.com/adinapoli/rusholme/issues/212) | :green_circle: |
| [#923](https://github.com/adinapoli/rusholme/issues/923) | Parser: bare-context lookahead escapes its syntactic unit — constrained sigs after multi-paren constructors fail to parse (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#573](https://github.com/adinapoli/rusholme/issues/573) | GRIN backend: polymorphic Prelude functions produce broken codegen | [#529](https://github.com/adinapoli/rusholme/issues/529) | :green_circle: |
| [#569](https://github.com/adinapoli/rusholme/issues/569) | GRIN/LLVM backend: support dictionary-passing in codegen | [#556](https://github.com/adinapoli/rusholme/issues/556) | :green_circle: |
| [#583](https://github.com/adinapoli/rusholme/issues/583) | Implement VarTagNode handling in LLVM backend for partial applications | — | :green_circle: |
| [#589](https://github.com/adinapoli/rusholme/issues/589) | LLVM backend: ptr/i64 return type confusion causes segfaults | [#573](https://github.com/adinapoli/rusholme/issues/573) | :green_circle: |
| [#925](https://github.com/adinapoli/rusholme/issues/925) | Higher-kinded user class: showing a method result fails to link (`dict$Show_0`) (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#934](https://github.com/adinapoli/rusholme/issues/934) | CoreType cannot represent type-variable application (needs AppTy for higher-kinded classes) (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#925](https://github.com/adinapoli/rusholme/issues/925) | :green_circle: |
| [#926](https://github.com/adinapoli/rusholme/issues/926) | Expose the Functor/Applicative/Monad hierarchy — `>>=` not in scope, `do` only works for IO (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#889](https://github.com/adinapoli/rusholme/issues/889), [#934](https://github.com/adinapoli/rusholme/issues/934) | :green_circle: |
| [#938](https://github.com/adinapoli/rusholme/issues/938) | Nested do-blocks of different monads share one monad metavariable (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#926](https://github.com/adinapoli/rusholme/issues/926) | :green_circle: |
| [#939](https://github.com/adinapoli/rusholme/issues/939) | IO action values are memoised — running the same action twice performs its effect once (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#926](https://github.com/adinapoli/rusholme/issues/926) | :green_circle: |
| [#940](https://github.com/adinapoli/rusholme/issues/940) | `pure` through a dictionary parameter drops its argument (higher-kinded class from another module) (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#926](https://github.com/adinapoli/rusholme/issues/926) | :green_circle: |
| [#941](https://github.com/adinapoli/rusholme/issues/941) | do-notation at IO bypasses `instance Monad IO` in favour of structural GRIN sequencing (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#939](https://github.com/adinapoli/rusholme/issues/939) | :white_circle: |
| [#943](https://github.com/adinapoli/rusholme/issues/943) | Do-block tail action values are never performed (`main = do { act }` runs nothing) (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#939](https://github.com/adinapoli/rusholme/issues/939) | :green_circle: |
| [#944](https://github.com/adinapoli/rusholme/issues/944) | Action values returned from functions are consumed by the return-site force (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#939](https://github.com/adinapoli/rusholme/issues/939) | :white_circle: |
| [#947](https://github.com/adinapoli/rusholme/issues/947) | Pure payload inside a multiply-performed IO action is recomputed on every perform (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#939](https://github.com/adinapoli/rusholme/issues/939) | :white_circle: |
| [#927](https://github.com/adinapoli/rusholme/issues/927) | No `Show` instance for tuples — `print (x, y)` does not compile (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#928](https://github.com/adinapoli/rusholme/issues/928) | Prelude/`Data.List` gaps: `maximum`, `minimum`, `sort`, `sortBy`, `nub`, `foldl'` (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#970](https://github.com/adinapoli/rusholme/issues/970) | Prelude breadth: 31 everyday list functions still not in scope (`elem`, `zip`, `lookup`, `span`, …) (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#928](https://github.com/adinapoli/rusholme/issues/928), [#952](https://github.com/adinapoli/rusholme/issues/952) | :green_circle: |
| [#929](https://github.com/adinapoli/rusholme/issues/929) | `show` on a `String` renders a character list instead of a quoted string (`Show` needs `showList`) (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#948](https://github.com/adinapoli/rusholme/issues/948) | :green_circle: |
| [#930](https://github.com/adinapoli/rusholme/issues/930) | `Show` instances for tuple widths 6..15 (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#927](https://github.com/adinapoli/rusholme/issues/927) | :green_circle: |
| [#948](https://github.com/adinapoli/rusholme/issues/948) | Class default methods crash when reached through a context-carrying instance dictionary (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#951](https://github.com/adinapoli/rusholme/issues/951) | `Eq` and `Ord` have no default methods — every instance must define all of them (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#948](https://github.com/adinapoli/rusholme/issues/948) | :green_circle: |
| [#952](https://github.com/adinapoli/rusholme/issues/952) | No `Eq`/`Ord` instances for lists, `Maybe`, `Either`, `Ordering` or tuples (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#951](https://github.com/adinapoli/rusholme/issues/951), [#948](https://github.com/adinapoli/rusholme/issues/948) | :green_circle: |
| [#954](https://github.com/adinapoli/rusholme/issues/954) | `foldl'` is not strict — there is no `seq` primop and bang patterns are discarded (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#928](https://github.com/adinapoli/rusholme/issues/928) | :green_circle: |
| [#972](https://github.com/adinapoli/rusholme/issues/972) | `div`/`mod` truncate toward zero instead of negative infinity (H2010 §6.4.2) (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#970](https://github.com/adinapoli/rusholme/issues/970) | :green_circle: |
| [#958](https://github.com/adinapoli/rusholme/issues/958) | parser: a tuple whose first component is an infix application fails to parse (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | — | :green_circle: |
| [#962](https://github.com/adinapoli/rusholme/issues/962) | Instances are identified by line/column only, so instances in different modules collide (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#889](https://github.com/adinapoli/rusholme/issues/889) | :green_circle: |
| [#961](https://github.com/adinapoli/rusholme/issues/961) | Parse errors are discarded by the multi-module parse phase, surfacing as misleading downstream errors | — | :green_circle: |
| [#964](https://github.com/adinapoli/rusholme/issues/964) | `__rhc_force` dispatch is a whole-program tag switch — per-force cost grows with library size (epic [#845](https://github.com/adinapoli/rusholme/issues/845)) | [#865](https://github.com/adinapoli/rusholme/issues/865) | :green_circle: |
| [#973](https://github.com/adinapoli/rusholme/issues/973) | REPL boot set omits Data.Char: a `Data.List → Data.Char` import silently drops the whole module (`++` unknown) (found while implementing [#970](https://github.com/adinapoli/rusholme/issues/970)) | [#970](https://github.com/adinapoli/rusholme/issues/970) | :green_circle: |
| [#767](https://github.com/adinapoli/rusholme/issues/767) | ccall: derive C signatures from declared Haskell types (drop RTS symbol allowlist) | [#536](https://github.com/adinapoli/rusholme/issues/536) | :white_circle: |
| [#787](https://github.com/adinapoli/rusholme/issues/787) | rts: growable shadow-stack buffer (replace fixed 8 MB cap) | [#780](https://github.com/adinapoli/rusholme/issues/780) | :white_circle: |
| [#789](https://github.com/adinapoli/rusholme/issues/789) | backend: emit shadow-stack tracking in __rhc_force and __rhc_apply helpers | [#780](https://github.com/adinapoli/rusholme/issues/780) | :white_circle: |
| [#790](https://github.com/adinapoli/rusholme/issues/790) | backend: per-*Node liveness analysis to avoid shadow-stack over-rooting | [#780](https://github.com/adinapoli/rusholme/issues/780) | :white_circle: |
| [#799](https://github.com/adinapoli/rusholme/issues/799) | backend: tail-call self-recursive monomorphic functions | — | :white_circle: |
| [#800](https://github.com/adinapoli/rusholme/issues/800) | backend: elide __rhc_force when scrutinee is statically WHNF | — | :white_circle: |
| [#801](https://github.com/adinapoli/rusholme/issues/801) | rts: drop n_fields from Node header + low-bit pointer tagging | — | :white_circle: |
| [#813](https://github.com/adinapoli/rusholme/issues/813) | Int wraps at 63 bits (tagged immediates) — diverges from GHC's 64-bit Int | — | :white_circle: |
| [#815](https://github.com/adinapoli/rusholme/issues/815) | Per-module LLVM IR fails the verifier: cross-module/context function references | [#436](https://github.com/adinapoli/rusholme/issues/436) | :white_circle: |
| [#816](https://github.com/adinapoli/rusholme/issues/816) | Extend cheap-thunk speculation beyond +/-/* binary ops | — | :white_circle: |
| [#817](https://github.com/adinapoli/rusholme/issues/817) | Generalise return-value unboxing: CPR-only workers, Bool/enum results, product CPR | — | :white_circle: |
| [#840](https://github.com/adinapoli/rusholme/issues/840) | Cache-only codegen blocked by tag-registry / __rhc_force coverage of cached modules | [#815](https://github.com/adinapoli/rusholme/issues/815) | :white_circle: |
| [#908](https://github.com/adinapoli/rusholme/issues/908) | REPL incremental codegen cannot dispatch Lam-bodied dictionary methods for boot-defined dictionaries | — | :white_circle: |
| [#976](https://github.com/adinapoli/rusholme/issues/976) | backend: division by zero is unchecked on native (garbage / SIGFPE / SIGSEGV instead of an error) | — | :green_circle: |
| [#994](https://github.com/adinapoli/rusholme/issues/994) | backend: primop dispatch matches by Name.base — user bindings with a primop base name can be shadowed | — | :white_circle: |
| [#1004](https://github.com/adinapoli/rusholme/issues/1004) | codegen: where-bound function over-applying a function-valued argument prints heap pointer | [#664](https://github.com/adinapoli/rusholme/issues/664) | :white_circle: |
| [#1008](https://github.com/adinapoli/rusholme/issues/1008) | backend: prune force/apply dispatch tags by reachability and outline __rhc_apply bodies | [#964](https://github.com/adinapoli/rusholme/issues/964) | :white_circle: |
| [#1011](https://github.com/adinapoli/rusholme/issues/1011) | AOT segfault when a thunk evaluates to a partial application/closure | [#764](https://github.com/adinapoli/rusholme/issues/764) | :white_circle: |
| [#1012](https://github.com/adinapoli/rusholme/issues/1012) | reusing an IO action passed as a function parameter performs its effect only once | [#939](https://github.com/adinapoli/rusholme/issues/939) | :white_circle: |
| [#1019](https://github.com/adinapoli/rusholme/issues/1019) | backend: per-class tag-region capacities and all-P apply dispatch density across incremental batches | [#964](https://github.com/adinapoli/rusholme/issues/964) | :white_circle: |

### Epic [#515](https://github.com/adinapoli/rusholme/issues/515): Support Laziness (Call-by-Need Evaluation)

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#502](https://github.com/adinapoli/rusholme/issues/502) | Simple peano number program segfaults | [#55](https://github.com/adinapoli/rusholme/issues/55) | :green_circle: |
| [#516](https://github.com/adinapoli/rusholme/issues/516) | Lazy let bindings (call-by-need for let-bound variables) | [#502](https://github.com/adinapoli/rusholme/issues/502) | :green_circle: |
| [#517](https://github.com/adinapoli/rusholme/issues/517) | Lazy function arguments (thunk non-constructor call arguments) | [#516](https://github.com/adinapoli/rusholme/issues/516) | :green_circle: |
| [#518](https://github.com/adinapoli/rusholme/issues/518) | Lazy non-App constructor arguments (Case/Bind chain thunking) | [#517](https://github.com/adinapoli/rusholme/issues/517) | :green_circle: |
| [#545](https://github.com/adinapoli/rusholme/issues/545) | LLVM backend: force F-tagged thunks in native compiler path | [#517](https://github.com/adinapoli/rusholme/issues/517) | :green_circle: |
| [#546](https://github.com/adinapoli/rusholme/issues/546) | Lazy arguments for partial/over-saturated/higher-order applications | [#517](https://github.com/adinapoli/rusholme/issues/517) | :green_circle: |
| [#549](https://github.com/adinapoli/rusholme/issues/549) | Lazy wrapping for primop arguments | [#545](https://github.com/adinapoli/rusholme/issues/545) | :white_circle: |
| [#551](https://github.com/adinapoli/rusholme/issues/551) | Lazy arguments for higher-order function applications | [#546](https://github.com/adinapoli/rusholme/issues/546) | :white_circle: |
| [#519](https://github.com/adinapoli/rusholme/issues/519) | Call-by-need for top-level CAFs (Constant Applicative Forms) | — | :white_circle: |
| [#521](https://github.com/adinapoli/rusholme/issues/521) | Blackhole detection for self-referential thunk forcing | — | :white_circle: |
| [#913](https://github.com/adinapoli/rusholme/issues/913) | GRIN: nested-application arguments in lazy positions are evaluated eagerly | — | :white_circle: |
| [#1013](https://github.com/adinapoli/rusholme/issues/1013) | function arguments are evaluated eagerly — `const 7 (error "boom")` throws instead of returning 7 | — | :white_circle: |

---

## Epic [#754](https://github.com/adinapoli/rusholme/issues/754): From 'toy' to 'half toy'

> Tracks the "half toy" bar (benchmark-credible compute, correctness foot-guns, Prelude completeness).
> Follow-on epic #845 tracks the path from half-toy to compile-from-Hackage.

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#754](https://github.com/adinapoli/rusholme/issues/754) | Epic: Bring Rusholme back to 'half toy' — benchmark-credible compute + correctness foot-guns + Prelude completeness | — | :white_circle: |

## M2: Basic Programs

> **Goal:** ADTs, pattern matching, type classes, modules, minimal Prelude.

### Epic [#365](https://github.com/adinapoli/rusholme/issues/365): Module System & Multi-Module Compilation

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#366](https://github.com/adinapoli/rusholme/issues/366) | Define module interface representation (ModIface) with `.rhi` serialisation | [#38](https://github.com/adinapoli/rusholme/issues/38) | :green_circle: |
| [#367](https://github.com/adinapoli/rusholme/issues/367) | Implement module graph and topological compilation order | [#29](https://github.com/adinapoli/rusholme/issues/29) | :green_circle: |
| [#368](https://github.com/adinapoli/rusholme/issues/368) | Implement compilation session (CompileEnv) | [#366](https://github.com/adinapoli/rusholme/issues/366), [#367](https://github.com/adinapoli/rusholme/issues/367) | :green_circle: |
| [#369](https://github.com/adinapoli/rusholme/issues/369) | Implement implicit Prelude import | [#368](https://github.com/adinapoli/rusholme/issues/368) | :green_circle: |
| [#443](https://github.com/adinapoli/rusholme/issues/443) | Introduce LanguageExtension EnumSet and module parse cache | [#368](https://github.com/adinapoli/rusholme/issues/368) | :green_circle: |
| [#371](https://github.com/adinapoli/rusholme/issues/371) | Implement recompilation avoidance via `.rhi` fingerprinting | [#366](https://github.com/adinapoli/rusholme/issues/366), [#368](https://github.com/adinapoli/rusholme/issues/368) | :green_circle: |
| [#456](https://github.com/adinapoli/rusholme/issues/456) | 371 follow-up: enable full end-to-end caching once per-module .bc artifacts land | [#371](https://github.com/adinapoli/rusholme/issues/371), [#436](https://github.com/adinapoli/rusholme/issues/436) | :white_circle: |
| ~~[#370](https://github.com/adinapoli/rusholme/issues/370)~~ | ~~Bootstrap Prelude from Haskell source~~ (superseded by [#529](https://github.com/adinapoli/rusholme/issues/529)) | — | :green_circle: |
| [#436](https://github.com/adinapoli/rusholme/issues/436) | design: use LLVM bitcode (`.bc`) as per-module backend artifact | [#366](https://github.com/adinapoli/rusholme/issues/366), [#368](https://github.com/adinapoli/rusholme/issues/368) | :green_circle: |
| [#433](https://github.com/adinapoli/rusholme/issues/433) | Research: Definition-level inter-module dependency graph (beyond `.hs-boot`) | [#366](https://github.com/adinapoli/rusholme/issues/366), [#367](https://github.com/adinapoli/rusholme/issues/367), [#368](https://github.com/adinapoli/rusholme/issues/368) | :green_circle: |
| [#453](https://github.com/adinapoli/rusholme/issues/453) | backend: .bc artifacts use path-inferred name instead of declared module name | [#436](https://github.com/adinapoli/rusholme/issues/436) | :white_circle: |
| [#989](https://github.com/adinapoli/rusholme/issues/989) | import specs: wired-in Prelude names ignore Prelude import lists/hiding | [#823](https://github.com/adinapoli/rusholme/issues/823) | :green_circle: |
| [#990](https://github.com/adinapoli/rusholme/issues/990) | renamer: qualified imports and as-aliases are not resolved | [#823](https://github.com/adinapoli/rusholme/issues/823) | :white_circle: |
| [#998](https://github.com/adinapoli/rusholme/issues/998) | modules: import specs are not applied to interface re-export construction | [#823](https://github.com/adinapoli/rusholme/issues/823) | :white_circle: |

### Epic [#10](https://github.com/adinapoli/rusholme/issues/10): Bootstrap Self-Compiled Prelude

Previous issues #58–#61 (hardcoded Prelude stubs) are closed as superseded — that work was delivered under other PRs. The new goal is a real `lib/Prelude.hs` compiled by Rusholme itself.

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#527](https://github.com/adinapoli/rusholme/issues/527) | Implement `foreign import prim` syntax and compilation | — | :green_circle: |
| [#537](https://github.com/adinapoli/rusholme/issues/537) | Respect `NoImplicitPrelude` in renamer and typechecker builtin initialization | [#527](https://github.com/adinapoli/rusholme/issues/527) | :green_circle: |
| [#528](https://github.com/adinapoli/rusholme/issues/528) | Write `lib/Prelude.hs` with basic types and functions (no type classes) | [#527](https://github.com/adinapoli/rusholme/issues/527) | :green_circle: |
| [#529](https://github.com/adinapoli/rusholme/issues/529) | Bootstrap Prelude: compile `lib/Prelude.hs` and wire into implicit import | [#527](https://github.com/adinapoli/rusholme/issues/527), [#528](https://github.com/adinapoli/rusholme/issues/528) | :green_circle: |
| [#530](https://github.com/adinapoli/rusholme/issues/530) | Implement dictionary-passing translation for type classes | — | :green_circle: |
| [#531](https://github.com/adinapoli/rusholme/issues/531) | Add type class definitions and instances to `lib/Prelude.hs` | [#528](https://github.com/adinapoli/rusholme/issues/528), [#529](https://github.com/adinapoli/rusholme/issues/529), [#530](https://github.com/adinapoli/rusholme/issues/530) | :green_circle: |
| [#555](https://github.com/adinapoli/rusholme/issues/555) | Implement default method compilation for type classes | [#530](https://github.com/adinapoli/rusholme/issues/530) | :green_circle: |
| [#556](https://github.com/adinapoli/rusholme/issues/556) | Insert dictionary arguments at type class method call sites | [#530](https://github.com/adinapoli/rusholme/issues/530) | :green_circle: |
| [#557](https://github.com/adinapoli/rusholme/issues/557) | Persist ClassEnv across REPL inputs in session state | [#530](https://github.com/adinapoli/rusholme/issues/530) | :green_circle: |
| [#578](https://github.com/adinapoli/rusholme/issues/578) | Fix JIT segfault when calling typeclass methods across REPL inputs | [#557](https://github.com/adinapoli/rusholme/issues/557) | :green_circle: |
| [#582](https://github.com/adinapoli/rusholme/issues/582) | Typeclass functions do not carry constraint correctly | [#578](https://github.com/adinapoli/rusholme/issues/578) | :green_circle: |
| [#607](https://github.com/adinapoli/rusholme/issues/607) | REPL: type class method calls fail at JIT execution time | [#578](https://github.com/adinapoli/rusholme/issues/578) | :green_circle: |
| [#609](https://github.com/adinapoli/rusholme/issues/609) | Implement string-as-[Char] and Prelude loading for native JIT REPL | [#557](https://github.com/adinapoli/rusholme/issues/557), [#529](https://github.com/adinapoli/rusholme/issues/529) | :green_circle: |
| [#612](https://github.com/adinapoli/rusholme/issues/612) | REPL: result display via Haskell's Show typeclass | [#607](https://github.com/adinapoli/rusholme/issues/607) | :green_circle: |
| [#615](https://github.com/adinapoli/rusholme/issues/615) | GRIN evaluator: support dictionary-passing for typeclass dispatch | [#612](https://github.com/adinapoli/rusholme/issues/612) | :green_circle: |
| [#616](https://github.com/adinapoli/rusholme/issues/616) | Module interface cache (.rhi) does not store ClassEnv or DictNameMap | [#612](https://github.com/adinapoli/rusholme/issues/612) | :green_circle: |
| [#617](https://github.com/adinapoli/rusholme/issues/617) | Show Char and Show String instances lack escape sequence handling | [#612](https://github.com/adinapoli/rusholme/issues/612) | :green_circle: |
| [#682](https://github.com/adinapoli/rusholme/issues/682) | showLitChar does not handle non-printable characters above \DEL (codepoint > 127) | [#617](https://github.com/adinapoli/rusholme/issues/617) | :green_circle: |
| [#618](https://github.com/adinapoli/rusholme/issues/618) | Native LLVM backend segfaults on dictionary-passing codegen | [#612](https://github.com/adinapoli/rusholme/issues/612) | :green_circle: |
| [#621](https://github.com/adinapoli/rusholme/issues/621) | Unit and integer 0 are indistinguishable in JIT result formatting | [#612](https://github.com/adinapoli/rusholme/issues/612) | :green_circle: |
| [#623](https://github.com/adinapoli/rusholme/issues/623) | Where-clause bindings not in scope during renaming/typechecking | — | :green_circle: |
| [#624](https://github.com/adinapoli/rusholme/issues/624) | Runtime segfault in programs combining many different thunk types in long do-blocks | [#618](https://github.com/adinapoli/rusholme/issues/618) | :green_circle: |
| [#631](https://github.com/adinapoli/rusholme/issues/631) | Regression in infinite list support: REPL crashes on `take 3 [1..]` after prior range expression | [#624](https://github.com/adinapoli/rusholme/issues/624) | :green_circle: |
| [#636](https://github.com/adinapoli/rusholme/issues/636) | Refactor TagTable into persistent TagRegistry + transient TranslationContext | [#631](https://github.com/adinapoli/rusholme/issues/631) | :green_circle: |
| [#558](https://github.com/adinapoli/rusholme/issues/558) | Implement recursive instance context constraint resolution | [#530](https://github.com/adinapoli/rusholme/issues/530) | :green_circle: |
| [#559](https://github.com/adinapoli/rusholme/issues/559) | Support class constraints in user-written type signatures | [#530](https://github.com/adinapoli/rusholme/issues/530) | :green_circle: |
| [#641](https://github.com/adinapoli/rusholme/issues/641) | Polymorphic Show instances fail in native AOT path for Maybe/Either | [#629](https://github.com/adinapoli/rusholme/issues/629) | :green_circle: |
| [#644](https://github.com/adinapoli/rusholme/issues/644) | Desugarer discards annotated expression in TypeAnn — replaces with unit_0 | [#641](https://github.com/adinapoli/rusholme/issues/641) | :green_circle: |
| [#645](https://github.com/adinapoli/rusholme/issues/645) | Single-file CLI commands do not propagate Prelude class env | [#641](https://github.com/adinapoli/rusholme/issues/641) | :green_circle: |
| [#566](https://github.com/adinapoli/rusholme/issues/566) | Typechecker: support declaration-order-independent inference | — | :green_circle: |
| [#567](https://github.com/adinapoli/rusholme/issues/567) | Parser: support parenthesised-pattern LHS in function bindings | — | :green_circle: |
| [#591](https://github.com/adinapoli/rusholme/issues/591) | Wire Prelude into REPL session for WASM target | [#529](https://github.com/adinapoli/rusholme/issues/529) | :green_circle: |
| [#592](https://github.com/adinapoli/rusholme/issues/592) | GRIN evaluator drops first IO action with eta-reduced bindings in do-blocks | [#591](https://github.com/adinapoli/rusholme/issues/591) | :green_circle: |
| [#739](https://github.com/adinapoli/rusholme/issues/739) | prelude: adding (!!) breaks #660 class-default e2e at runtime | — | :white_circle: |

### Epic [#14](https://github.com/adinapoli/rusholme/issues/14): Memory Management (Arena → Immix GC)

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#70](https://github.com/adinapoli/rusholme/issues/70) | Define runtime allocator interface for GC-swappable heap | [#56](https://github.com/adinapoli/rusholme/issues/56) | :green_circle: |
| [#71](https://github.com/adinapoli/rusholme/issues/71) | Implement Immix block and line allocator | [#70](https://github.com/adinapoli/rusholme/issues/70) | :green_circle: |
| [#776](https://github.com/adinapoli/rusholme/issues/776) | rts: wire ImmixGc behind --rts=arena\|immix backend selector | [#71](https://github.com/adinapoli/rusholme/issues/71) | :green_circle: |
| [#777](https://github.com/adinapoli/rusholme/issues/777) | rts: split Immix allocator into small + overflow cursors | [#71](https://github.com/adinapoli/rusholme/issues/71) | :green_circle: |
| [#72](https://github.com/adinapoli/rusholme/issues/72) | Implement Immix mark-and-sweep collection | [#71](https://github.com/adinapoli/rusholme/issues/71) | :green_circle: |
| [#779](https://github.com/adinapoli/rusholme/issues/779) | rts: per-constructor pointer-mask tables for precise GC tracing | [#72](https://github.com/adinapoli/rusholme/issues/72) | :green_circle: |
| [#780](https://github.com/adinapoli/rusholme/issues/780) | backend: shadow-stack ABI for precise GC roots | [#72](https://github.com/adinapoli/rusholme/issues/72) | :green_circle: |
| [#781](https://github.com/adinapoli/rusholme/issues/781) | rts: auto-trigger collection from the allocator based on a heap budget | [#72](https://github.com/adinapoli/rusholme/issues/72) | :green_circle: |
| [#73](https://github.com/adinapoli/rusholme/issues/73) | Implement Immix opportunistic defragmentation | [#72](https://github.com/adinapoli/rusholme/issues/72) | :green_circle: |
| [#74](https://github.com/adinapoli/rusholme/issues/74) | Research: ASAP-style static deallocation via GRIN analysis | [#44](https://github.com/adinapoli/rusholme/issues/44) | :white_circle: |

---

## M2.5: Package Ecosystem

> **Design:** `docs/decisions/0008-rhc-internal-package-ecosystem.md`
>
> **Rule:** Anything requiring Rusholme internals or PrimOps goes in an `rhc-*`
> package. Pure Haskell code goes in `base`. This decouples `base` from the
> compiler version (GHC's "relocatable base" lesson).

### Epic [#648](https://github.com/adinapoli/rusholme/issues/648): rhc-internal and the Package Ecosystem

#### Phase 0 — Compiler correctness (prerequisite)

These existing issues must be resolved before any Phase 1 work begins:

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#531](https://github.com/adinapoli/rusholme/issues/531) | Add `Eq`/`Ord`/`Num` type classes to `lib/Prelude.hs` | [#530](https://github.com/adinapoli/rusholme/issues/530) | :green_circle: |
| [#659](https://github.com/adinapoli/rusholme/issues/659) | Lambda lifter propagates outer lambda's parameter as free variable from inner lifted lambda | [#531](https://github.com/adinapoli/rusholme/issues/531) | :green_circle: |
| [#660](https://github.com/adinapoli/rusholme/issues/660) | Default method in class declaration causes subsequent class method to be unbound in typechecker | [#531](https://github.com/adinapoli/rusholme/issues/531) | :green_circle: |
| [#616](https://github.com/adinapoli/rusholme/issues/616) | Module interface cache (`.rhi`) does not store `ClassEnv` or `DictNameMap` | [#612](https://github.com/adinapoli/rusholme/issues/612) | :green_circle: |
| [#615](https://github.com/adinapoli/rusholme/issues/615) | GRIN evaluator: support dictionary-passing for typeclass dispatch | [#612](https://github.com/adinapoli/rusholme/issues/612) | :green_circle: |
| [#566](https://github.com/adinapoli/rusholme/issues/566) | Typechecker: support declaration-order-independent inference | — | :green_circle: |
| [#623](https://github.com/adinapoli/rusholme/issues/623) | Where-clause bindings not in scope during renaming/typechecking | — | :green_circle: |

#### Phase 1 — Package infrastructure

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#649](https://github.com/adinapoli/rusholme/issues/649) | Implement `.rhc-pkg` package descriptor format and parser | — | :green_circle: |
| [#650](https://github.com/adinapoli/rusholme/issues/650) | Implement package store layout at `~/.rhc/store/` | [#649](https://github.com/adinapoli/rusholme/issues/649) | :green_circle: |
| [#675](https://github.com/adinapoli/rusholme/issues/675) | Package store: replace hardcoded VERSION constant with build-time version | [#650](https://github.com/adinapoli/rusholme/issues/650) | :green_circle: |
| [#676](https://github.com/adinapoli/rusholme/issues/676) | Package store: use platform-independent path separators | [#650](https://github.com/adinapoli/rusholme/issues/650) | :green_circle: |
| [#651](https://github.com/adinapoli/rusholme/issues/651) | Implement `rhc-pkg` tool (list/describe/install/unregister/check) | [#650](https://github.com/adinapoli/rusholme/issues/650) | :green_circle: |
| [#652](https://github.com/adinapoli/rusholme/issues/652) | Add `--package-db` flag to `rhc` compiler | [#650](https://github.com/adinapoli/rusholme/issues/650) | :green_circle: |
| [#687](https://github.com/adinapoli/rusholme/issues/687) | compileProgram: emit 'module not found' diagnostic for missing imports | [#652](https://github.com/adinapoli/rusholme/issues/652) | :green_circle: |

#### Phase 2 — Boot packages as real packages

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#653](https://github.com/adinapoli/rusholme/issues/653) | Extract `rhc-prim` boot package from `lib/Prelude.hs` | Phase 1 complete | :white_circle: |
| [#654](https://github.com/adinapoli/rusholme/issues/654) | Create `rhc-internal` boot package (magic types + primitive instances) | [#653](https://github.com/adinapoli/rusholme/issues/653), Phase 0 complete | :white_circle: |
| [#655](https://github.com/adinapoli/rusholme/issues/655) | Create `base` boot package (pure Haskell standard library) | [#654](https://github.com/adinapoli/rusholme/issues/654) | :white_circle: |
| [#656](https://github.com/adinapoli/rusholme/issues/656) | Shrink `known.zig` and `env.zig` to boot package names only | [#655](https://github.com/adinapoli/rusholme/issues/655), [#652](https://github.com/adinapoli/rusholme/issues/652) | :white_circle: |
| [#837](https://github.com/adinapoli/rusholme/issues/837) | Milestone 1b: pre-install boot packages into rhc-store at build time | [#652](https://github.com/adinapoli/rusholme/issues/652) | :large_blue_circle: |

#### Phase 3 — base as pure Haskell (stub)

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#657](https://github.com/adinapoli/rusholme/issues/657) | Epic: Phase 3 — base as pure Haskell (version boundary enforcement) | Phase 2 complete | :white_circle: |

#### Phase 4 — Cabal compatibility (stub)

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#658](https://github.com/adinapoli/rusholme/issues/658) | Epic: Phase 4 — Cabal compatibility (long-term north star) | Phase 3 complete | :white_circle: |
| [#1029](https://github.com/adinapoli/rusholme/issues/1029) | rhc CLI: GHC-compatible query flags and driver invocation for Cabal | [#658](https://github.com/adinapoli/rusholme/issues/658) | :green_circle: |
| [#1030](https://github.com/adinapoli/rusholme/issues/1030) | Cabal compatibility: `rhc` compiler flavour — patch, design doc and probe harness | [#658](https://github.com/adinapoli/rusholme/issues/658), [#1029](https://github.com/adinapoli/rusholme/issues/1029) | :green_circle: |
| [#1032](https://github.com/adinapoli/rusholme/issues/1032) | GHC-compat driver: enforce package visibility and unit-id flags | [#1029](https://github.com/adinapoli/rusholme/issues/1029) | :green_circle: |
| [#1033](https://github.com/adinapoli/rusholme/issues/1033) | GHC-compat driver: inject -X extensions and chase --make imports transitively | [#1029](https://github.com/adinapoli/rusholme/issues/1029) | :yellow_circle: |
| [#1034](https://github.com/adinapoli/rusholme/issues/1034) | GHC-compat driver: honor -hidir/-hiedir/-stubdir and exclude boot artifacts | [#1029](https://github.com/adinapoli/rusholme/issues/1029) | :white_circle: |
| [#1035](https://github.com/adinapoli/rusholme/issues/1035) | GHC-compat driver: enforce -static and -w/-W* warnings; tighten flag classification | [#1029](https://github.com/adinapoli/rusholme/issues/1029) | :white_circle: |
| [#1036](https://github.com/adinapoli/rusholme/issues/1036) | GHC-compat driver: define CPP and C/asm/object input behavior | [#1029](https://github.com/adinapoli/rusholme/issues/1029) | :white_circle: |
| [#1038](https://github.com/adinapoli/rusholme/issues/1038) | rhc pkg: implement GHC-pkg-compatible dump/init/update/register protocol | [#1030](https://github.com/adinapoli/rusholme/issues/1030), [#837](https://github.com/adinapoli/rusholme/issues/837) | :green_circle: |
| [#1039](https://github.com/adinapoli/rusholme/issues/1039) | Cabal RHC flavour: compile/validate patches and wire cabal-install | [#1029](https://github.com/adinapoli/rusholme/issues/1029), [#1030](https://github.com/adinapoli/rusholme/issues/1030), [#1038](https://github.com/adinapoli/rusholme/issues/1038), [#1040](https://github.com/adinapoli/rusholme/issues/1040) | :large_blue_circle: |
| [#1040](https://github.com/adinapoli/rusholme/issues/1040) | GHC-compat driver: support -clear-package-db/-global-package-db/-user-package-db | [#1029](https://github.com/adinapoli/rusholme/issues/1029), [#1030](https://github.com/adinapoli/rusholme/issues/1030) | :green_circle: |
| [#1041](https://github.com/adinapoli/rusholme/issues/1041) | Cabal RHC flavour: library builds and package registration | [#1030](https://github.com/adinapoli/rusholme/issues/1030), [#1039](https://github.com/adinapoli/rusholme/issues/1039), [#1038](https://github.com/adinapoli/rusholme/issues/1038), [#1032](https://github.com/adinapoli/rusholme/issues/1032) | :white_circle: |
| [#1044](https://github.com/adinapoli/rusholme/issues/1044) | Boot store follow-up: REPL cached boot loading design and ModIface import serialization | [#837](https://github.com/adinapoli/rusholme/issues/837), [#840](https://github.com/adinapoli/rusholme/issues/840) | :white_circle: |
| [#1045](https://github.com/adinapoli/rusholme/issues/1045) | Boot-store policy: package version negotiation, duplicate-module handling and prefix-aware tests | [#837](https://github.com/adinapoli/rusholme/issues/837) | :white_circle: |
| [#1047](https://github.com/adinapoli/rusholme/issues/1047) | rhc pkg follow-up: multi-instance UnitId mapping, locking and cache recache semantics | [#1038](https://github.com/adinapoli/rusholme/issues/1038) | :white_circle: |
| [#1048](https://github.com/adinapoli/rusholme/issues/1048) | rhc pkg follow-up: remaining GHC-pkg commands, global DB layout unification and mixed-root policy | [#1038](https://github.com/adinapoli/rusholme/issues/1038) | :white_circle: |
| [#1050](https://github.com/adinapoli/rusholme/issues/1050) | GHC-compat driver: support RHC_PACKAGE_PATH/GHC_PACKAGE_PATH and -no-global-package-db | [#1040](https://github.com/adinapoli/rusholme/issues/1040) | :yellow_circle: |
| [#1053](https://github.com/adinapoli/rusholme/issues/1053) | rhc pkg: accept Haskell string gaps and align control escapes with Cabal parser | [#1038](https://github.com/adinapoli/rusholme/issues/1038) | :white_circle: |
| [#1054](https://github.com/adinapoli/rusholme/issues/1054) | Docs/diagnostics cleanup: refresh Cabal compatibility notes and HOME-unset message | [#1040](https://github.com/adinapoli/rusholme/issues/1040) | :white_circle: |
| [#1059](https://github.com/adinapoli/rusholme/issues/1059) | GHC-compat driver: eager validation and diagnostics for explicit -package-db paths | [#1050](https://github.com/adinapoli/rusholme/issues/1050), [#1040](https://github.com/adinapoli/rusholme/issues/1040) | :white_circle: |
| [#1060](https://github.com/adinapoli/rusholme/issues/1060) | Package visibility follow-up: exact unit-qualified ownership, fallback resolution and deterministic iteration | [#1032](https://github.com/adinapoli/rusholme/issues/1032) | :white_circle: |
| [#1061](https://github.com/adinapoli/rusholme/issues/1061) | Package visibility test/cleanup follow-up: blocked-cascade tests, escaping and dead helper cleanup | [#1032](https://github.com/adinapoli/rusholme/issues/1032) | :white_circle: |
| [#1062](https://github.com/adinapoli/rusholme/issues/1062) | Cabal patch validator: reject empty patch files and verify expected file application | [#1039](https://github.com/adinapoli/rusholme/issues/1039) | :white_circle: |
| [#1064](https://github.com/adinapoli/rusholme/issues/1064) | GHC-compat e2e tests: sanitize package-path environment in remaining fixtures | [#1050](https://github.com/adinapoli/rusholme/issues/1050) | :white_circle: |
| [#920](https://github.com/adinapoli/rusholme/issues/920) | build.zig bootstrap step does not track boot .hs sources — stale rhc-store after editing lib/ | [#837](https://github.com/adinapoli/rusholme/issues/837) | :green_circle: |

---

## M3: GRIN Optimisations

> **Goal:** Dead code elimination, unboxing, heap-to-stack, heap points-to analysis.

### Epic [#7](https://github.com/adinapoli/rusholme/issues/7): GRIN Optimisation Passes

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#44](https://github.com/adinapoli/rusholme/issues/44) | Implement heap points-to analysis for GRIN | [#40](https://github.com/adinapoli/rusholme/issues/40) | :white_circle: |
| [#45](https://github.com/adinapoli/rusholme/issues/45) | Implement GRIN dead code elimination | [#44](https://github.com/adinapoli/rusholme/issues/44) | :white_circle: |
| [#46](https://github.com/adinapoli/rusholme/issues/46) | Implement evaluated case elimination | [#44](https://github.com/adinapoli/rusholme/issues/44) | :white_circle: |
| [#47](https://github.com/adinapoli/rusholme/issues/47) | Implement sparse case optimisation | [#44](https://github.com/adinapoli/rusholme/issues/44) | :white_circle: |
| [#48](https://github.com/adinapoli/rusholme/issues/48) | Implement unboxing optimisation | [#44](https://github.com/adinapoli/rusholme/issues/44) | :white_circle: |
| [#49](https://github.com/adinapoli/rusholme/issues/49) | Implement heap-to-stack conversion | [#44](https://github.com/adinapoli/rusholme/issues/44) | :white_circle: |

---

## M4: Multi-backend + Polish

> **Goal:** Wasm output, REPL, improved diagnostics.

### Epic [#15](https://github.com/adinapoli/rusholme/issues/15): REPL / Interactive Mode

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#75](https://github.com/adinapoli/rusholme/issues/75) | Implement basic REPL loop (read-eval-print with interpreter) | [#50](https://github.com/adinapoli/rusholme/issues/50), [#51](https://github.com/adinapoli/rusholme/issues/51) | :green_circle: |
| [#76](https://github.com/adinapoli/rusholme/issues/76) | Implement REPL auto-completion and multi-line input | [#75](https://github.com/adinapoli/rusholme/issues/75) | :green_circle: |
| [#487](https://github.com/adinapoli/rusholme/issues/487) | REPL stdin reader drops first byte of subsequent lines in piped mode | [#75](https://github.com/adinapoli/rusholme/issues/75) | :green_circle: |
| [#514](https://github.com/adinapoli/rusholme/issues/514) | Show type error diagnostics in REPL :type command | [#75](https://github.com/adinapoli/rusholme/issues/75) | :green_circle: |
| [#499](https://github.com/adinapoli/rusholme/issues/499) | Browser REPL: multiline :{ / :} blocks not working like native CLI | — | :white_circle: |
| [#506](https://github.com/adinapoli/rusholme/issues/506) | Simple anonymous lambda application doesn't work in the REPL | — | :white_circle: |
| [#977](https://github.com/adinapoli/rusholme/issues/977) | REPL segfaults on higher-order expressions (`map (*2)`, `maybe 0 id`, `flip const 1 2`) | — | :white_circle: |
| [#987](https://github.com/adinapoli/rusholme/issues/987) | repl: stdout redirected to a regular file is overwritten/corrupted (positional writer restarts at offset 0) | — | :white_circle: |
| [#997](https://github.com/adinapoli/rusholme/issues/997) | repl/jit: rts_error terminates the REPL process instead of being contained as a structured error | [#976](https://github.com/adinapoli/rusholme/issues/976) | :white_circle: |
| [#1014](https://github.com/adinapoli/rusholme/issues/1014) | REPL segfaults after evaluation followed by a new declaration and another evaluation | [#964](https://github.com/adinapoli/rusholme/issues/964) | :white_circle: |
| [#1020](https://github.com/adinapoli/rusholme/issues/1020) | repl: roll back session state when JIT declaration registration fails | [#964](https://github.com/adinapoli/rusholme/issues/964) | :white_circle: |

### Epic: Multi-Backend Architecture

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#395](https://github.com/adinapoli/rusholme/issues/395) | Implement multi-backend architecture with GraalVM via Sulong | [#57](https://github.com/adinapoli/rusholme/issues/57) | :green_circle: |
| [#336](https://github.com/adinapoli/rusholme/issues/336) | Investigate running rusholme on GraalVM via Sulong | [#395](https://github.com/adinapoli/rusholme/issues/395) | :green_circle: |
| [#397](https://github.com/adinapoli/rusholme/issues/397) | Investigate: GraalVM build integration and Nix packaging | [#395](https://github.com/adinapoli/rusholme/issues/395) | :white_circle: |
| [#398](https://github.com/adinapoli/rusholme/issues/398) | Research: GraalVM backend testing strategy for CI | [#395](https://github.com/adinapoli/rusholme/issues/395) | :white_circle: |

### Epic [#709](https://github.com/adinapoli/rusholme/issues/709): Native rusholme-lsp Language Server

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#709](https://github.com/adinapoli/rusholme/issues/709) | Epic: Native rusholme-lsp Language Server | — | :white_circle: |

### Epic [#16](https://github.com/adinapoli/rusholme/issues/16): WebAssembly Output

| # | Issue | Deps | Status |
|---|-------|------|--------|
| [#77](https://github.com/adinapoli/rusholme/issues/77) | Configure LLVM backend to emit WebAssembly | [#57](https://github.com/adinapoli/rusholme/issues/57), [#395](https://github.com/adinapoli/rusholme/issues/395) | :green_circle: |
| [#474](https://github.com/adinapoli/rusholme/issues/474) | WASM backend emits non-standard env imports preventing WASI runtime execution | [#77](https://github.com/adinapoli/rusholme/issues/77) | :green_circle: |
| [#477](https://github.com/adinapoli/rusholme/issues/477) | WASM backend has unresolved external imports (env::puts, env::rts_alloc) | [#474](https://github.com/adinapoli/rusholme/issues/474) | :green_circle: |
| [#479](https://github.com/adinapoli/rusholme/issues/479) | Implement Show typeclass and fix print PrimOp desugaring | [#477](https://github.com/adinapoli/rusholme/issues/477) | :white_circle: |
| [#480](https://github.com/adinapoli/rusholme/issues/480) | Reduce WASM binary WASI import footprint to minimum required set | [#477](https://github.com/adinapoli/rusholme/issues/477) | :white_circle: |
| [#471](https://github.com/adinapoli/rusholme/issues/471) | Implement WASM runtime execution | [#77](https://github.com/adinapoli/rusholme/issues/77) | :white_circle: |
| [#472](https://github.com/adinapoli/rusholme/issues/472) | Implement WASM module linking | [#77](https://github.com/adinapoli/rusholme/issues/77) | :white_circle: |
| [#78](https://github.com/adinapoli/rusholme/issues/78) | Port Zig runtime to WebAssembly (WASI) | [#77](https://github.com/adinapoli/rusholme/issues/77), [#56](https://github.com/adinapoli/rusholme/issues/56) | :white_circle: |
| [#79](https://github.com/adinapoli/rusholme/issues/79) | Run compiled Haskell in the browser via Wasm | [#78](https://github.com/adinapoli/rusholme/issues/78) | :white_circle: |
| [#626](https://github.com/adinapoli/rusholme/issues/626) | WASM REPL: user-defined recursive functions fail with TypeMismatch | — | :white_circle: |

---

## Dependency Graph (Critical Path)

The longest dependency chain to M1 (`main = putStrLn "Hello"`):

```
#68 naming research
 └─► #69 unique supply
      ├─► #34 Core IR types ──► #36 HM inference ──► #38 desugarer
      └─► #40 GRIN IR types ──► #41 pretty-printer ─┐
                               │                     │
                               ├─► #42 Core→GRIN research ──► #313 lambda lifting ──► #314 Core→GRIN simple
                               │                                                       ├─► #315 eval/apply gen ──► #317 partial app
                               │                                                       │
                               ├─► #330 PrimOps definition (Decision #0001)
                               │         │
                               │         └─► Provides primitive operations for RTS
                               │
                               ├─► #318 evaluator state ──► #319 simple eval ──► #320 App/Case eval
                               │                                                  ├─► #51 IO prims (via #330)
                               │                                                  └─► #52 arith prims (via #330)
                               │
                               │   #314 + #315 + #320 + #51 ──► #321 end-to-end integration  ✓ interpreter path
                               │
                               └─► #54 LLVM codegen ──► #55 GRIN exprs ─┐
                                                                         ├─► #57 link & run  ✓ compiler path
                                                        #53✓ LLVM bindings ──► #56 Zig runtime ─┘

#17✓ SourceSpan ──► #18 diagnostics ──► #36 (also needs diagnostics)

#22✓ parser research ──► #23 tokens ─┐
#24✓ unicode ────────────────────────┼─► #25 lexer ──► #26 layout ──► #29 parser ──► #30/#31/#32/#33
#17✓ SourceSpan ─────────────────────┘
```

**Legend:** :white_circle: Not started | :large_blue_circle: In progress | :green_circle: Done
