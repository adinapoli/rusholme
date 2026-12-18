# Decision 658: Cabal Compatibility — `rhc` Compiler Flavour and Probe Contract

**Date:** 2026-12-17
**Status:** Proposed
**Issues:** #1030 (design doc, probe harness, companion Cabal patch), #1032 (package visibility/unit-id enforcement), #1034 (ordered output directories and boot-artifact exclusion), #1040 (package-DB stack flags), #1050 (package-path env seeding and `-no-global-package-db`), #658 (Phase 4 epic)
**Depends on:** #1029 (GHC-compatible `rhc` CLI query and driver flags)

---

## Context

`docs/decisions/0008-rhc-internal-package-ecosystem.md` sets Phase 4 of the
package ecosystem as Cabal compatibility: users should be able to write
`compiler: rhc` in `cabal.project` (optionally with
`with-compiler: <path>`), Cabal should recognise `rhc` as a compiler flavour,
and `rhc` should implement enough of the GHC command-line surface for Cabal to
drive it. `compiler:` takes a compiler flavour, not a `CompilerId` (see
[Flavour Model](#flavour-model)).

Today none of that is true:

- In Cabal 3.14.1.0 and 3.16.1.0,
  `Distribution.Compiler.classifyCompilerFlavor "rhc"` produces
  `OtherCompiler "rhc"`, not a first-class flavour.
- `Distribution.Simple.Configure.configCompilerEx`, `configCompiler` and
  `getInstalledPackages` dispatch only `GHC`, `GHCJS` and `UHC` (plus
  `HaskellSuite` in 3.14, where it remains alongside the new `RHC` arm); any
  other flavour dies with `UnknownCompilerException` /
  `HowToFindInstalledPackages`. `getPackageDBContents` only falls back to the
  same failing `getInstalledPackages` for other flavours.
- `Distribution.Simple.Program.GHC.renderGhcOptions` rejects every flavour
  except `GHC` and `GHCJS`.
- `Distribution.Simple.GHC.ImplInfo.getImplInfo` only handles `GHC` and
  `GHCJS`. `GhcImplInfo` feature booleans and `getLanguages` are driven by the
  GHC version number; treating `rhc 0.1.0` as a GHC version would select
  pre-GHC-7 behaviour (Haskell98, older flag expectations).
- Before #1029, the `rhc` CLI rejects Cabal's probe flags at the top level with
  clap's `Invalid argument '--numeric-version'` diagnostic. `rhc build` accepts
  only its own long options.

Cabal probes the compiler through a small, concrete CLI contract
(`--numeric-version`, `--supported-languages`, `--info`,
`--print-global-package-db`, `--print-libdir`, `--show-options`) and then
invokes it in GHC mode (`--make`, `-c`, package database flags, unit-id flags,
optimisation flags, `-outputdir`/`-odir`/`-hidir`/`-stubdir`, `-i*`, etc.).
#1029 implements that CLI layer in `rhc`; #1030 defines the Cabal-side model
and provides an executable probe harness that validates the contract.

### Planning note on tracking

`ROADMAP.md` tracks #1029, #1030 and #1040 under Phase 4 (#658). The
remaining follow-up issues referenced below (#1032 and #1038, #1039, #1041)
are tracked on GitHub; adding their ROADMAP rows is deferred to the
project-planning workflow. This decision does not edit `DESIGN.md` or
`ROADMAP.md`.

---

## Decision Summary

1. **Dedicated `RHC` constructor** in `Cabal-syntax`'s
   `Distribution.Compiler.CompilerFlavor`, with `classifyCompilerFlavor "rhc"`
   returning `RHC`, pretty-printing as `rhc`, and `RHC` added to
   `knownCompilerFlavors`.
2. **New `Distribution.Simple.RHC` module** providing `configure`,
   `configureCompiler` (probes `rhc --numeric-version`, `--supported-languages`
   and `--info` through `GHC.Internal`, hard-codes
   `compilerLanguages = [(Haskell2010, "-XHaskell2010")]`, sets
   `compilerCompat = []` and derives `AbiTag` from `Project Unit Id`),
   `compilerProgramDb`, `getInstalledPackages`, `getPackageDBContents` and an
   RHC-specific `getInstalledPackagesMonitorFiles` (no inheritance of GHC's
   `~/.ghc/...` user-DB heuristic). `rhcProgram` and `rhcPkgProgram` are
   registered in `Program.Builtin`/`Program` (so `--with-rhc`,
   `--with-rhc-pkg`, `--with-compiler` and `--with-hc-pkg` are honoured and
   `restoreProgramDb` retains them) and re-exported from `RHC`; `rhcProgram`
   runs `--numeric-version` and unconditionally prepends `-package-env=-` via
   its post-configure hook, while `rhcPkgProgram` uses the `rhc-pkg` program
   key, inherits the configured `rhc` executable path, and prepends the `pkg`
   subcommand. `rhcImplInfo` lives in `Distribution.Simple.GHC.ImplInfo` and is
   re-exported from `RHC`.
3. **Reuse GHC option rendering and build plumbing by explicit `RHC` arms**, not
   by string checks: allow `RHC` in `renderGhcOptions`, add `RHC` to
   `getImplInfo`/`ghcSupported`, and route `RHC` executable builds through the
   existing `GHC.buildExe` path (registered in the `ghcProgram` slot or
   parameterised GHC build lookups). Libraries and package registration are
   documented as deferred (see [Scope and Follow-ups](#scope-and-follow-ups)).
4. **Canonical package tool is `rhc pkg`**, matching the implemented
   `src/packages/pkg_cmd.zig` surface (#651). A standalone `rhc-pkg` executable
   is only needed if Cabal requires a distinct binary later; patched
   `rhcPkgProgram` is keyed `rhc-pkg` in `ProgramDb` but resolves to the
   configured `rhc` executable with a default `pkg` argument. GHC-compatible
   `rhc pkg dump`/`init`/`update` operations are follow-up work (#1038), and
   package-database stack flags are implemented in #1040 (environment seeding
   and `-no-global-package-db` in #1050); the current JSON store is not
   parseable by Cabal's `HcPkg` reader.
5. **`-c` is compile-only, not C-object compilation**: map it to per-module
   artifact emission without linking (the same semantics as
   `rhc build --no-link`). `rhc` is not a C compiler driver. Full Cabal library
   builds remain out of scope until per-module artifacts and registration meet
   Cabal's expectations (#1041).
6. **Executable-only, boot-store-backed scope for the first slice**: the probe
   harness validates all query responses and a Cabal-shaped `rhc --make` simple
   executable build. Do not claim end-to-end `cabal build` works until the
   package-tool, library and patch-validation follow-ups land (#1038, #1039,
   #1041).
7. **Probe harness is a Zig test suite** (`tests/cabal_probe_test.zig`, suite
   `cabal-probe`, wired as `zig build test-cabal-probe` and included in
   `zig build test`). Pure parse-shape validators run on fixtures; integration
   probes run against `zig-out/bin/rhc` and skip only on the exact pre-#1029
   clap diagnostic, so they start exercising the real CLI automatically once
   #1029 lands.

---

## Flavour Model

### Identity

```haskell
-- Distribution.Compiler (Cabal-syntax)
data CompilerFlavor
  = GHC
  | GHCJS
  | ...
  | RHC
  | OtherCompiler String

classifyCompilerFlavor "rhc" == RHC
prettyShow RHC == "rhc"
RHC `elem` knownCompilerFlavors
```

The project setting is `compiler: rhc`, which Cabal parses as a
`Flag CompilerFlavor` via `explicitEitherParsec` (EOF-required);
`compiler: rhc-0.1` is rejected there, not parsed as an id. The `rhc-0.1`
hyphenated form belongs to `CompilerId`'s own `Parsec`/`Pretty` instance
(`CompilerId RHC (mkVersion [0, 1])`); at configure time Cabal derives the
compiled identity by probing `rhc --numeric-version`:

```haskell
Compiler
  { compilerId = CompilerId RHC versionFromNumericVersion
  , compilerAbiTag = ... -- derived from "Project Unit Id" if present
  , compilerCompat = []
  , compilerLanguages = [(Haskell2010, "-XHaskell2010")]
  , compilerExtensions = extensionsFromSupportedLanguages
  , compilerProperties = ghcInfoMap
  }
```

- `compilerCompat = []`: RHC is not a GHC compatibility shim and does not claim
  a GHC version. Code that asks `compilerCompatVersion GHC` must not silently
  take GHC-specific branches for RHC; residual branches that still consult
  `compilerVersion` or `compilerCompatVersion` are listed under
  [Residual GHC-version branches](#residual-ghc-version-branches).
- Cabal's `compilerLanguages` is exactly `[(Haskell2010, "-XHaskell2010")]`
  for RHC; `configureCompiler` sets it directly (RHC does not export a separate
  `getLanguages` helper).
  Cabal's GHC implementation currently hard-codes a language list based on
  `GhcImplInfo` and the GHC version; calling `ghcVersionImplInfo` with
  `0.1.0` would produce pre-GHC-7 behaviour (Haskell98 only), so RHC must
  supply its own constant `rhcImplInfo` and language result. Rusholme does not
  advertise Haskell98.
- `GHC.Internal.getExtensions` parses each `--supported-languages` line
  through Cabal's `Extension` parser. `Haskell2010` is parsed as
  `UnknownExtension "Haskell2010"` by that parser; Cabal keeps it as an
  extension entry, so the line is harmless in `--supported-languages`, but the
  language list must still come from the fixed `(Haskell2010, "-XHaskell2010")`
  entry above. #1029 emits exactly one line per `LanguageExtension` (after the
  leading `Haskell2010`), with no paired `No*`/positive lines; RHC therefore
  sets `reportsNoExt = False`, so `GHC.Internal.getExtensions` synthesises both
  enable and disable forms for every line.
- `rhcImplInfo` is a constant `GhcImplInfo` value, independent of the RHC
  version:

  | Field | Value | Rationale |
  |---|---|---|
  | `supportsHaskell2010` | `True` | `-XHaskell2010` is accepted |
  | `supportsGHC2021`, `supportsGHC2024` | `False` | Not supported |
  | `reportsNoExt` | `False` | #1029 emits one line per `LanguageExtension`; Cabal synthesises the complementary polarity |
  | `alwaysNondecIndent` | `False` | No legacy layout quirk |
  | `flagGhciScript` | `False` | No GHCi script support |
  | `flagProfAuto`, `flagProfLate` | `False` | No profiling flags |
  | `flagPackageConf` | `False` | Package databases use `-package-db` |
  | `flagDebugInfo`, `flagHie` | `False` | No `-g`; `-hiedir` is accepted and recorded in order but is a no-op (`flagHie = False`), since no `.hie` files are emitted |
  | `supportsDebugLevels` | `False` | No numeric `-g` levels |
  | `supportsPkgEnvFiles` | `False` | `rhc` does not read `.ghc.environment` files; `-package-env=-` is tolerated as a no-op |
  | `flagWarnMissingHomeModules` | `True` | `-Wmissing-home-modules` is accepted |
  | `unitIdForExes` | `True` | Cabal's simple-executable invocation passes `-this-unit-id`; validated and collision-checked since #1032 |

### GHC-specific Cabal branches added by the companion patches

The patches slice the existing GHC machinery rather than duplicating it.
Both patches touch the same eleven files:

- `Cabal-syntax/src/Distribution/Compiler.hs`: add `RHC` to
  `CompilerFlavor` and `knownCompilerFlavors`; pretty-printing falls through
  to `lowercase (show RHC)` = `"rhc"`.
- `Cabal/src/Distribution/Simple/RHC.hs` (new): `configure`,
  `configureCompiler`, `compilerProgramDb`, `getInstalledPackages`,
  `getPackageDBContents` and RHC-specific
  `getInstalledPackagesMonitorFiles`; re-exports `rhcProgram`,
  `rhcPkgProgram` (defined in `Program.Builtin`) and `rhcImplInfo` (defined in
  `GHC.ImplInfo`). Probe helpers are not re-implemented: `configureCompiler`
  calls `GHC.Internal.getExtensions`, `getGhcInfo`, `targetPlatform` and
  `configureToolchain`, hard-codes
  `compilerLanguages = [(Haskell2010, "-XHaskell2010")]`, sets
  `compilerCompat = []`, and derives `AbiTag` from `Project Unit Id` (3.14
  uses `Map.lookup ... >>= stripPrefix (prettyShow compilerId <> "-")`; 3.16
  uses `stripCommonPrefix`). `getInstalledPackages'` skips `UserPackageDB`
  because RHC has no implicit user database; `getInstalledPackagesMonitorFiles`
  uses `--print-global-package-db` for `GlobalPackageDB`, the explicit path for
  `SpecificPackageDB`, and returns no monitor file for `UserPackageDB` (never
  GHC's `~/.ghc/<platform-version>/package.conf.d` heuristic).
- `Cabal/src/Distribution/Simple/Program/Builtin.hs` and
  `Distribution/Simple/Program.hs`: define/export/register `rhcProgram` and
  `rhcPkgProgram` in `builtinPrograms`, so `--with-rhc`, `--with-rhc-pkg`,
  `--with-compiler` and `--with-hc-pkg` are honoured and `restoreProgramDb`
  preserves them. `rhcProgram` finds its version via `--numeric-version` and
  unconditionally prepends `-package-env=-` in its post-configure hook;
  `rhcPkgProgram` is keyed as `rhc-pkg`, adds the `pkg` subcommand, and is
  specialised in `compilerProgramDb` (`rhcPkgProgramFor`) to find the
  configured `rhc` executable (no separate `rhc-pkg` binary exists).
- `Cabal/src/Distribution/Simple/Configure.hs`: add `RHC` arms in
  `configCompilerEx`, `getInstalledPackages`, `getPackageDBContents` and
  `getInstalledPackagesMonitorFiles` (calling the RHC-specific helper). 3.16
  also adds arms in `configCompiler` and `configCompilerProgDb`; 3.14 has no
  separate functions and keeps its existing `HaskellSuite` dispatch alongside
  `RHC`.
- `Cabal/src/Distribution/Simple/Setup/Config.hs`: add
  `(Flag RHC, ([], ["rhc"]), "compile with RHC")` to `configureOptions`'s
  `choiceOpt`, so `commandShowOptions` emits `--rhc` and the Setup `configure`
  round-trip selects RHC instead of falling back to GHC.
- `Cabal/src/Distribution/Simple/GHC/ImplInfo.hs`: add only constant
  `rhcImplInfo` (no `rhcVersionImplInfo`) and an `RHC` case in `getImplInfo`.
  `rhcImplInfo` sets `reportsNoExt = False` to match #1029's
  one-line-per-`LanguageExtension` output.
- `Cabal/src/Distribution/Simple/Program/GHC.hs`: allow `RHC` in the
  `renderGhcOptions` flavour guard.
- `Cabal/src/Distribution/Simple/Compiler.hs`: make `ghcSupported` accept `RHC`
  (the property lookup is `--info`-driven, not version-driven).
- `Cabal/src/Distribution/Simple/Build.hs`: add `RHC` to `flavorToProgram`
  (`rhcProgram`), route `buildExe RHC` to `GHC.buildExe` (the configured `rhc`
  executable is registered in the `ghcProgram` slot), and make `buildLib RHC`
  explicitly fail with `BuildingNotSupportedWithCompiler` (library builds and
  registration tracked in #1041).
- `Cabal/Cabal.cabal`: register `Distribution.Simple.RHC`.

#### Version differences between 3.14 and 3.16

- 3.14 still has `HaskellSuite` dispatch in `Configure.hs` and `Build.hs`;
  3.16 does not. The 3.14 patch preserves those arms and adds `RHC` beside
  them.
- 3.16 `Builtin.ghcProgram` conditionally adds `-package-env=-` for GHC >=
  8.4.4 (`ignorePackageEnv`); 3.14's `ghcProgram` has no such post-conf hook.
  RHC's `rhcProgram` adds `-package-env=-` unconditionally in both patches
  because #1029 always accepts it.
- 3.16 splits compiler/program configuration into `configureCompiler`,
  `compilerProgramDb`, `configCompiler` and `configCompilerProgDb`; 3.14 has
  only `configCompilerEx`/`configure`, so the 3.14 patch exposes the same split
  inside `Distribution.Simple.RHC` without touching Configure functions that do
  not exist there.
- 3.16 has `runGHCWithResponseFile`; 3.14 does not.

#### Residual GHC-version branches

`compilerCompat = []` means `compilerCompatVersion GHC comp` returns `Nothing`,
and `compilerVersion comp` is RHC's own version (`0.1.0`). The shared GHC build
plumbing still contains gates that consult those values; they are documented
here and tracked in #1039 (slice D) rather than silently assumed to be covered by
`rhcImplInfo`:

- Response files (3.16 `Program/GHC.hs:runGHCWithResponseFile`): the
  `compilerCompatVersion GHC` check yields `False`, so Cabal invokes `rhc`
  directly instead of using a `@response-file` (safe for the simple executable
  smoke; long command lines may need explicit RHC handling).
- Split objects (both versions, `renderGhcOptions`): `Nothing` matches the
  old-GHC fallback and may emit `-split-objs` if the user enables
  `--enable-split-objs` (off by default).
- C++ options (both versions, `renderGhcOptions`): `Nothing` selects `-optc`
  instead of `-optcxx`.
- `GHC/Build/Link.hs` version gate: `compilerVersion comp < mkVersion [7, 7]`
  is True for RHC 0.1.0, so Cabal deletes an existing target before linking as
  for old GHCs; other version checks in `Link.hs` (for example
  `supportsFLinkRts = compilerVersion comp >= mkVersion [9, 0]`) also see
  0.1.0.

The companion patch artifact targets Cabal tags `Cabal-v3.14.1.0` and
`Cabal-v3.16.1.0` separately; each patch is generated against its own pristine
tree and validated with `patch --dry-run -p1` plus an applied-tree `cmp` check.
Both patches are compile-validated (sub-step A of #1039) against pristine
`Cabal-syntax` + `Cabal` libraries with GHC 9.12.2 / cabal-install 3.16.1.0
via `contrib/cabal/validate-patches.sh`. Sub-step B adds the compiled
`rhc-cabal-golden` driver (`contrib/cabal/golden/`) and
`contrib/cabal/validate-golden.sh`; it validates the patched 3.16.1.0
flavour, probe/configure, option rendering, monitor files and package-tool
argv against `rhc` (passing 2026-12-18). See `contrib/cabal/README.md`
(companion artifact) for base tags, apply instructions, hunk map, validation
commands/status and remaining sub-steps C–E (#1039).

---

## Probe Contract

Cabal's GHC driver queries the compiler before any build. The table below is
the contract #1029 implements and `tests/cabal_probe_test.zig` validates.

| Invocation | Cabal consumer | Required output shape |
|---|---|---|
| `rhc --numeric-version` | `ghcProgram` version finder; `CompilerId RHC <version>` | Exactly one Cabal `Version` line (`0.1.0\n`), exit 0, no stderr. Validator: dot-separated decimal components, no `v` prefix or extra tokens. |
| `rhc -package-env=- --supported-languages` | `getExtensions` / `compilerExtensions` | Exit 0, no stderr; one extension name per line; first line `Haskell2010`; alphanumeric tokens only; includes `NoImplicitPrelude`, `OverloadedStrings`, `ScopedTypeVariables`, `TypeApplications`. |
| `rhc -package-env=- --info` | `getGhcInfo`, `targetPlatform`, `compilerProperties`, `ghcSupported` capability flags | Exit 0, no stderr; stdout is one Haskell `Read`-able `[(String, String)]` list followed only by whitespace. Cabal parses it with `reads` and fails with `CantParseGHCOutput` if the result is not `[(i, ss)]` with `all isSpace ss`. |
| `rhc --print-global-package-db` | `GHC.getGlobalPackageDB` | Exit 0, no stderr; one trimmed non-empty line containing the boot store's global package database path. Cabal strips trailing whitespace. |
| `rhc --print-libdir` | `GHC.getLibDir` | Exit 0, no stderr; one trimmed non-empty line containing the baked-in Rusholme library directory. |
| `rhc --show-options` | GHC-compatible feature probing / tooling compatibility | Exit 0, no stderr; one option token per line, each starting with `-`, no whitespace inside a line. Cabal 3.16's `Distribution.Simple.GHC` configure path does not shell out to `--show-options`; it is part of the #1029/#1030 compatibility surface and some Cabal-based tooling queries it. |

### `--info` keys

The `--info` association list must be valid Haskell syntax: strings use double
quotes with Haskell escapes, pairs are parenthesised, and commas may sit at the
start of continuation lines in the GHC layout style. `parseInfo` in the harness
accepts multiline layout and Haskell `Read` string escapes including `\xNN\&`
(the form #1029 emits for control bytes), named ASCII escapes `\NUL`..`\US`,
`\SP`, `\DEL`, simple escapes `\a\b\f\n\r\t\v\\\"\'`, decimal/octal
escapes and the empty `\&` escape; it rejects missing brackets, trailing
garbage, unterminated strings, invalid escapes, non-pair elements and
non-string elements.

Required keys (presence asserted by the harness):

| Key | Purpose / expected value |
|---|---|
| `Project name` | Human-readable compiler name (non-empty) |
| `Project version` | Must equal `--numeric-version` (cross-checked by harness) |
| `Project Unit Id` | Compiler unit id used to derive Cabal's `AbiTag`, e.g. `rhc-0.1.0` |
| `Target platform` | Cabal platform triple parseable by `platformFromTriple`, e.g. `x86_64-linux` |
| `C compiler command` | C toolchain driver location (or empty when unused; key must exist) |
| `C compiler flags` | C compiler flags string |
| `C compiler link flags` | C linker flags string (Cabal also accepts legacy `Gcc Linker flags`) |
| `C++ compiler command` | C++ toolchain driver |
| `C++ compiler flags` | C++ compiler flags string |
| `ld command` | Linker location |
| `ld flags` | Linker flags string |
| `ar command` | Archiver location |
| `strip command` | Strip tool location |
| `Have interpreter` | Capability value `YES` or `NO` (Rusholme has no GHCi interpreter; expected `NO`) |
| `Support Backpack` | Capability value `YES` or `NO`; must be `NO` |
| `Uses unit IDs` | Capability value `YES` or `NO`; must be `YES` |
| `RTS ways` | Space-separated RTS-way description; key required even though RHC is not a GHC version |

Capability keys are read by `ghcSupported` as the literal string `"YES"`;
anything else means unsupported. Additional Cabal capability keys
(`Support parallel --make`, `Support reexported-modules`, `Requires unified
installed package IDs`, `Uses package keys`, `ar supports at file`, ...) may be
present as `YES`/`NO` when truthful; absence means `NO` once `ghcSupported`
accepts `RHC`.

---

## Option Mapping for Cabal Builds

Cabal's `renderGhcOptions` / `GHC.Build.*` emit GHC-style flags. #1029 maps
the subset needed by a simple executable onto the existing `cmdBuild`
pipeline (`-o`, optimisation level, package DB list, source paths). Anything
outside the supported set must produce a clear diagnostic naming the flag and
exit nonzero — **never silently ignore a codegen-changing flag**.

| GHC/Cabal flag | RHC mapping / status |
|---|---|
| `--make` | Whole-program build through the existing `cmdBuild` pipeline; input files/modules compiled and linked to `-o`. |
| `-c` | Compile-only, no link: emit per-module artifacts (equivalent to `rhc build --no-link`); see [`-c` semantics](#-c-semantics). |
| `-o <path>` | Output executable path in `--make` mode. |
| `-O`, `-O0`, `-O1`, `-O2` | Optimisation level for the build (default in `rhc build` otherwise). |
| `-package-db <path>` (repeatable) | Pushes a specific package database onto the ordered stack; entries are searched highest-precedence (last stack entry) first. |
| `-clear-package-db` | Empties the ordered package-database stack. Controls artifact lookup and package resolution; source-prepended boot modules remain present, though home imports of hidden package-owned boot modules are rejected by #1032. |
| `-global-package-db` | Pushes `GlobalPackageDB` (the boot-store root reported by `--print-global-package-db`) onto the stack. |
| `-user-package-db` | Pushes `UserPackageDB` (the user store root `~/.rhc/store/<arch>-<os>-<version>`) onto the stack; an unresolvable home directory diagnoses and fails. |
| `-no-user-package-db` | Removes `UserPackageDB` entries present in the stack at that point; a later `-user-package-db` may re-add one. RHC's default stack is `[GlobalPackageDB]`, with no implicit user DB. |
| `-no-global-package-db` | Removes `GlobalPackageDB` entries present in the stack at that point; a later `-global-package-db` may re-add one at the top. |
| `-hide-all-packages` | Build starts with no exposed packages. Home imports of hidden packages/modules diagnose `E019` (`package_hidden`) with a `-package` suggestion; package-owned boot sources stay source-compiled behind the scenes while user imports are filtered. |
| `-package <name>` / `-package-id <unit-id>` | Resolved against descriptor-backed package DBs plus boot-manifest fallback metadata; unknown names/unit ids diagnose `E018` (`package_not_found`) naming the flag. Exposure is explicit-only under `-hide-all-packages` (dependencies are preloaded but stay hidden); duplicate/flat-DB policy is first-match pending #1045. |
| `-this-unit-id <id>` | Validated for charset (`E020`) and collision-checked against known package unit ids (`E021`); salted into home-source `.rhi` cache fingerprints. Unit-qualified interface identity/registration remains #1041. |
| `-outputdir <dir>` | Sets all four output directories (`object`, `interface`, `hie`, `stub`) to `<dir>` at that point in the argument order; each defaults to `.`. A later specific flag overrides only its own directory, and a later `-outputdir` overrides earlier specific flags (GHC `setOutputDir` semantics). |
| `-odir <dir>` | Object/bitcode directory for per-module `.bc` artifacts; default `.` (or the last `-outputdir`). |
| `-hidir <dir>` | Interface directory for per-module `.rhi` artifacts; default `.` (or the last `-outputdir`). |
| `-hiedir <dir>` | Recorded in order (and overridden by a later `-outputdir`) as a validated no-op: RHC emits no `.hie` files and creates no directory. `flagHie` remains `False` and `-fwrite-ide-info` is rejected. |
| `-stubdir <dir>` | Recorded in order as a validated no-op while RHC has no FFI stub emission (no directory is created). |
| `-i`, `-i<dir>` | GHC import-path semantics: bare `-i` clears the search path, `-i<dir>` adds a source directory. |
| `-I<dir>` | C include search directory; preserved for FFI/C-backend use. |
| `-optP<arg>` | CPP preprocessor option; parsed and forwarded if preprocessing is used, otherwise must not change codegen silently. |
| `-XHaskell2010` | Selects Haskell 2010. Other `-X*` flags are accepted only when advertised by `--supported-languages`; unknown extensions diagnose clearly. |
| `-fbuilding-cabal-package` | Accepted Cabal marker (Cabal passes it unconditionally for package builds). |
| `-Wmissing-home-modules` | Accepted warning flag (`flagWarnMissingHomeModules = True`). |
| `-v0`, `-v` | Verbosity control; `-v0` silences compiler diagnostics on success. |
| `-j`, `-j<n>` | Accepted parallelism hint; may run serially until parallel build driving exists. |
| `-static` | Accepted/build-mode flag per #1029; behaviour documented by that CLI layer. |
| `-no-link` | Parse/typecheck/compile without final link (native counterpart of `-c` artifacts). |
| `@response-file` | Expand arguments from the response file before flag parsing (#1029 deliverable). |
| Unsupported codegen-changing flags (e.g. `-dynamic`, `-prof`, `-fllvm`, `-fPIC`, `-jsem`) | Reject with a clear diagnostic naming the flag; never silently ignore. |

### Package-database stack (#1040)

Cabal's package-DB stack renderer can emit `-clear-package-db`,
`-global-package-db` and `-user-package-db` in addition to `-package-db` and
`-no-user-package-db`. GHC applies these sequentially (`getUnitDbRefs`):
clearing empties the stack, add-flags push entries, and `-no-user-package-db`
removes user entries present at that point. `rhc` implements the same model
in `DriverOptions.package_db_stack` (`PackageDb = global | user | specific`):

- The parsed default stack is `[GlobalPackageDB]`; RHC has no implicit user
  DB.
- Flags are applied left to right and preserve duplicates; the last entry has
  the highest precedence. Lookup searches the stack in reverse so later DBs
  shadow earlier ones, matching `compile_env`'s first-match order.
- Resolution maps `GlobalPackageDB` to the boot-store root reported by
  `rhc --print-global-package-db`, `SpecificPackageDB path` to `path`, and
  explicit `UserPackageDB` to the user store root
  (`~/.rhc/store/<arch>-<os>-<version>`). A stack containing
  `-user-package-db` whose home-derived path cannot be resolved produces a
  structured stderr diagnostic and exit 1; a missing database directory is
  simply a lookup miss.
- `rhc build` keeps its existing order: explicit `--package-db` paths first,
  then the baked default global DB. The GHC-compat driver resolves its stack
  itself; `cmdBuild` no longer appends a hidden default, so
  `-clear-package-db` is effective.
- The resolved search paths feed descriptor-backed package resolution and
  visibility (#1032): `-hide-all-packages` / `-package` / `-package-id` /
  `-this-unit-id` are enforced against package-layout descriptors plus the
  shared boot manifest fallback. `-clear-package-db` cannot remove the
  source-prepended boot modules from compilation, but home imports of hidden
  package-owned boot modules are rejected (`E019`).
- Environment seeding (#1050): `RHC_PACKAGE_PATH` takes precedence over
  `GHC_PACKAGE_PATH` whenever it is present, including when set to empty.
  Entries are ordered top-to-bottom (first entry wins) and split on `:` on
  POSIX and `;` on Windows, matching `System.FilePath.splitSearchPath`; POSIX
  keeps empty components (and an empty value) as `.`, while Windows drops
  empty components and strips paired surrounding double quotes. An empty
  POSIX value or segment therefore loads artifacts from the current working
  directory; this matches GHC/POSIX `PATH` semantics, so use
  `-clear-package-db` or unset the variable for isolated builds.
  A trailing separator appends the default stack below the env entries. GHC
  appends `UserPkgDb, GlobalPkgDb`; RHC has no implicit user DB, so a trailing
  separator seeds `[GlobalPackageDB]` followed by the reversed env entries.
  Env entries are always specific database paths, never symbolic `global` or
  `user` wrappers, and map directly to artifact directories (`.rhi`/`.bc`); RHC
  does not append or rewrite to `package.conf.d` (that registry view remains
  #1038). Sequential flags apply after env seeding: `-clear-package-db` clears
  env-derived entries too (and suppresses their validation), pushes append,
  and `-no-global-package-db` filters every `.global` present at that point; a
  later `-global-package-db` re-adds one at the new top.
- Environment-path validation (#1050): env-derived DB paths are validated
  eagerly after argument parsing and before input resolution. A missing path
  fails with `rhc: package database '<path>' from <VAR> does not exist`; a
  non-directory path (including a single-file package-conf DB) fails with
  `rhc: package database '<path>' from <VAR> is not a directory (single-file
  package databases are not supported)`; other open failures produce
  `rhc: cannot open package database '<path>' from <VAR>: <error>`. These
  diagnostics exit 1 with empty stdout and no output executable. Explicit
  `-package-db` paths keep #1040's documented best-effort lookup-miss semantics
  (a missing directory is a lookup miss); eager path validation and diagnostics
  for explicit `-package-db` are tracked in #1059.
- Limits: package-DB flags control artifact lookup only. `-clear-package-db`
  and `-no-global-package-db` cannot hide the source-prepended boot modules,
  though home imports of hidden package-owned boot modules are rejected by
  #1032. Legacy flat DBs have no descriptors and become unexposed under
  `-hide-all-packages`; duplicate names/versions and flat-DB policy remain
  deterministic first-match pending #1045. Cabal's renderer does not emit the
  environment variables, but the driver accepts them for GHC parity.

### Output directories and boot artifacts (#1034)

GHC applies output-directory flags left to right (`setOutputDir`):
`-outputdir` sets the object, interface, HIE and stub directories at that
point, later `-odir`/`-hidir`/`-hiedir`/`-stubdir` flags override only their
own directory, and a later `-outputdir` overrides earlier specific flags.
`DriverOptions.output_dirs` models this as an ordered `OutputDirs` value
whose `object`, `interface`, `hie` and `stub` fields all default to `.`.
`-hiedir` and `-stubdir` are validated (missing or empty arguments diagnose)
and recorded with the correct ordering, but remain no-ops: RHC produces no
HIE files and no FFI stubs yet, so no directories or files are created for
them, `flagHie` stays `False`, and `-fwrite-ide-info` remains rejected.
Genuine `.hie` and FFI stub emission is follow-up work once HIE support and
the FFI bridge (#344) land, tracked in #1071.

The GHC-compatible driver always passes explicit artifact directories to
`cmdBuild` (`ArtifactOutput.rhi_dir = output_dirs.interface`,
`bc_dir = output_dirs.object`, at least `.`) with
`emit_boot_artifacts = false`. That also sets `cache_boot_sources = false` in
`cmdBuild`, disabling source-adjacent `.rhi` caching for driver invocations. `cmdBuild` and
`emitNative` thread the `ArtifactOutput` plan (`rhi_dir`, `bc_dir`,
`emit_boot_artifacts`) independently; `null` directory fields preserve the
native `rhc build` legacy behaviour when no `--artifact-dir` is supplied.

Canonical boot-package modules (detected by source path via
`bootPackageForSourceModule`, so a user file shadowing a boot-module name
still counts as user code) are always compiled and linked, but their `.rhi`
and `.bc` files are suppressed when `emit_boot_artifacts` is false. Package-
prefixed placement (`<pkg>-<version>/`) is used only for explicit boot-store
emission, never for ordinary user output directories (GHC driver directories
or `rhc build --artifact-dir`). The stage-2 bootstrap in `build.zig` opts in
explicitly with `--emit-boot-artifacts` alongside `--artifact-dir <store>`
(`rhc build --no-link --artifact-dir <store> --emit-boot-artifacts <prelude>`);
`rhc build --emit-boot-artifacts` without `--artifact-dir` is rejected with a
structured CLI diagnostic. In link mode,
the transient whole-program `.o` is emitted beside `-o` (`<output>.o`) and
deleted after linking; it is not a durable per-module artifact. Per-module
artifact names are deterministic (`Main.bc`/`Main.rhi` for top-level modules,
with dotted user module names becoming subdirectories).

---

## `-c` Semantics

Recommendation: **`rhc -c` means compile-only / per-module artifacts, not
C-object compilation.** `rhc` is not a C compiler driver and does not promise
GCC/Clang `-c` object files.

- In `--make` mode, RHC compiles the program and links the final executable
  (the path exercised by the probe harness).
- In `-c` mode, RHC compiles each requested module into its deterministic
  per-module artifacts without linking, mirroring `rhc build --no-link`:
  `.bc` files go to the object directory (`-odir`, default `.`) and `.rhi`
  files to the interface directory (`-hidir`, default `.`). `-outputdir`
  applies GHC's ordered all-directory semantics described above.
  `-hiedir`/`-stubdir` are validated recorded no-ops (no HIE or stub
  directories/files are created). Canonical boot-module artifacts are
  excluded from user output directories. `-c` never produces an executable
  and rejects `-o`.
- Cabal's library build path (`GHC.buildLib`) is nevertheless built around
  GHC's `.o`/`.hi` object pipeline and `ghc -c`; mapping `-c` this way is a
  first-class RHC semantic, not a drop-in GHC object-file substitute. Full
  library builds therefore need an explicit RHC build arm (or a later
  object-artifact layer), are out of scope for the first slice and are tracked
  in #1041.

---

## Package Tool Needs, Package DB Mapping and Library vs Executable Scope

### `rhc pkg` vs `ghc-pkg`

Issue #1030 names `rhc pkg` and `ghc-pkg dump`; `docs/decisions/0008` names a
standalone `rhc-pkg` tool; the implemented surface (#651,
`src/packages/pkg_cmd.zig`) is the subcommand `rhc pkg`. Recommendation:
**keep `rhc pkg` as the canonical tool**, and only add a `rhc-pkg` alias
executable if a future Cabal integration needs a distinct binary name.

Current `rhc pkg` subcommands (`list`, `describe`, `install`, `unregister`,
`check`) operate on `.rhc-pkg` descriptors and JSON `.conf` entries under the
store (`~/.rhc/store/<arch>-<os>-<version>/package.conf.d/`, #650). This is
**not** GHC's `ghc-pkg` textual `InstalledPackageInfo` protocol:

- Cabal's `HcPkg` (`Distribution.Simple.Program.HcPkg`) runs `ghc-pkg dump`, `init`,
  `update`/`register`/`recache` with `--package-db=...`/`--global` flags and
  parses stdout as `InstalledPackageInfo` fields (`name`, `version`, `id`,
  `exposed-modules`, `depends`, etc.).
- `rhc pkg describe` prints a human `name:`/`version:` block, and
  `rhc pkg list` prints `<name>-<version>` lines; neither is Cabal's
  `InstalledPackageInfo` serialisation.

Recommended follow-up (#1038): implement a **GHC-compatible `rhc pkg dump`
subset** plus `init` and `update`/`register` with `--package-db`, `--global`
and user-DB suppression flags, so the existing Cabal `HcPkg` protocol can be
reused (or a small patched `RHC` package-DB module can call it). Until then,
the patched Cabal slice's `getInstalledPackages`/`getPackageDBContents` cannot
read a populated RHC store end-to-end.

### Package database mapping

Cabal `PackageDB` stack entries map to RHC as follows:

- `GlobalPackageDB` -> the boot store root reported by
  `rhc --print-global-package-db` (baked-in path meaningful for the RHC store,
  not a user-home guess); the `package.conf.d` registry view is #1038.
- `SpecificPackageDB path` -> explicit `rhc build --package-db <path>`,
  driver `-package-db <path>` directory, or a `RHC_PACKAGE_PATH`/
  `GHC_PACKAGE_PATH` entry (#1050). A trailing separator in the env path
  appends `GlobalPackageDB` below those specific entries.
- `UserPackageDB` -> explicit `-user-package-db` maps to the user store root
  `~/.rhc/store/<arch>-<os>-<version>`; the default stack has no implicit user
  DB, and `-no-user-package-db` removes user entries present at that point.
  The `<store>/package.conf.d` registry view remains #1038; never silently
  alias it to the global boot store. The patched `getInstalledPackages'` skips
  `UserPackageDB` and `getInstalledPackagesMonitorFiles` returns no monitor
  file for it, so RHC never invents GHC's `~/.ghc/...` user database.
- `rhc --print-libdir` reports the baked-in Rusholme lib directory.
- Package-database stack flags are implemented in #1040; the GHC-compatible
  package-tool protocol is #1038.

### Libraries vs executables

| Aspect | First slice (this design + #1029) | Deferred follow-up |
|---|---|---|
| Executable (`--make`) | Supported via #1029 mapping to `cmdBuild`; validated by the probe harness smoke test | — |
| Query probes | All six validated by `tests/cabal_probe_test.zig` | — |
| Library (`-c`, build/register) | Documented semantics only; `buildLib RHC` rejects with `BuildingNotSupportedWithCompiler` | #1041: RHC library build/registration arm matching Cabal's `.o`/`.hi` expectations or RHC artifact semantics |
| Package DB read/write | Store path probes (`--print-global-package-db`) and ordered stack flags (#1040) | #1038: GHC-compatible `rhc pkg dump`/`init`/`update` and flags |
| Boot packages (`-package`/`-package-id`) | Descriptor/fallback resolution and visibility enforcement (#1032): exposed packages preload with their `depends` closure; missing packages diagnose `E018` | #1045: duplicate-version and legacy flat-DB policy; #1041: unit-qualified interface identity/registration |

The design does **not** claim end-to-end `cabal build` works in the first
slice: it is executable-only and boot-store-backed.

---

## Probe Harness and Test Strategy

### Before #1029

`tests/cabal_probe_test.zig` is registered in `build.zig` as suite
`cabal-probe` (`zig build test-cabal-probe`, also included in
`zig build test`), with the installed binary path baked in through
`cabal_probe_options.rhc_path` and `-Dtest-filter` support using the standard
`test_filters` mechanism. It contains:

- **Unconditional pure fixture tests**: version shape validator, `--info`
  Haskell-list parser (accepts GHC-shaped multiline fixture and Haskell `Read`
  escapes including `\xNN\&`, named ASCII escapes, simple escapes and
  decimal/octal escapes; rejects malformed inputs), supported-languages
  validator (first line `Haskell2010`, alphanumeric tokens, required
  extensions), path-output validator and show-options validator.
- **Runtime-gated integration probes**: the query sequence in Cabal order
  (`--numeric-version`, `-package-env=- --supported-languages`,
  `-package-env=- --info`, `--print-global-package-db`, `--print-libdir`,
  `--show-options`) asserting exit 0, empty stderr, parse shapes, required
  `--info` keys and capability values (`Support Backpack = NO`,
  `Uses unit IDs = YES`, `Have interpreter` is `YES`/`NO`), and cross-probe
  consistency (`Project version == --numeric-version`).
- **Cabal-shaped `--make` smoke** in a temp directory with absolute paths and
  `dist/build` + `dist/package.conf.inplace`: invokes
  `rhc --make -package-env=- -hide-all-packages -package base -this-unit-id
  rhc-cabal-probe-0.1.0 -O0 -outputdir <abs>/dist/build -odir <abs>/dist/build
  -hidir <abs>/dist/build -stubdir <abs>/dist/build -i -i<abs> -XHaskell2010
  -fbuilding-cabal-package -clear-package-db -global-package-db
  -no-user-package-db -Wmissing-home-modules -v0 <abs>/Main.hs -o
  <abs>/dist/build/rhc-cabal-probe`, then runs the binary and
  asserts stdout `rhc-cabal-probe\n`. `-package base` exposes the boot
  package under `-hide-all-packages` (#1032); `-clear-package-db` plus
  `-global-package-db` exercises the #1040 stack flags while retaining the
  boot package database.

The skip gate is deliberately narrow: both integration tests run
`rhc --numeric-version` first and return `error.SkipZigTest` only when exit is
1, stdout is empty, and stderr is exactly the pre-#1029 clap diagnostic
`Invalid argument '--numeric-version'\n`. Any other failure — including a
partial or regressed #1029 implementation — fails the test rather than skipping
so incompatibilities cannot hide.

### After #1029

The fixed #1029 branch emits `Haskell2010` first in `--supported-languages` and
all required `--info` keys (including `Project Unit Id`, the toolchain keys,
`Support Backpack = NO` and `Uses unit IDs = YES`). No test edits are needed
once that #1029 contract lands: the query sequence and the `--make` smoke run
automatically against the installed `zig-out/bin/rhc`. The suite depends on
`b.getInstallStep()` and is marked `has_side_effects = true` because the
installed binary is external to the run step's cache key. #1039 slice B adds
Cabal-side golden tests against the patched Cabal library in
`contrib/cabal/golden/` (run by `contrib/cabal/validate-golden.sh`); the probe
harness stays the fast CI gate for the CLI contract.

---

## Options Considered

### 1. Compiler flavour representation

| Option | Assessment |
|---|---|
| **New `RHC` constructor (chosen)** | First-class flavour: exhaustive `CompilerFlavor` matches surface every Cabal dispatch point at compile time; `classifyCompilerFlavor "rhc" -> RHC`, pretty `rhc`; clean place for `rhcImplInfo`, the fixed `(Haskell2010, "-XHaskell2010")` language entry, and `compilerCompat = []`. Requires touching each GHC dispatch (`Configure`, `Build`, `ImplInfo`, `renderGhcOptions`, `ghcSupported`) but those edits are small and explicit. |
| Map `OtherCompiler "rhc"` by string checks | Avoids changing `CompilerFlavor`, but scatters string comparisons across non-exhaustive branches, has no first-class flavour, and still must touch every GHC dispatch point. Error-prone and not upstreamable as a proper flavour. |
| Wrapper/shim named `ghc` | Lies about compiler identity; Cabal's `ghc` finder requires GHC >= 7.0.1, which `rhc 0.1.0` fails; triggers GHC-version-gated behaviour and expects `ghc-pkg`, whose protocol RHC's JSON store does not implement. |
| Claim GHC compatibility GHCJS-style | Wrong version timeline and capability gates (`impl(ghc)`, `__GLASGOW_HASKELL__` semantics); implies a GHC-compatible library/package ecosystem that does not exist. |

### 2. Package tool name

| Option | Assessment |
|---|---|
| **`rhc pkg` canonical (chosen)** | Matches the implemented `src/packages/pkg_cmd.zig` (#651) and gives one executable to ship. Cabal can route its package-tool program to `rhc` with a `pkg` subcommand. |
| Standalone `rhc-pkg` executable | Matches `docs/decisions/0008` wording and mirrors `ghc-pkg`, but duplicates dispatch/installation. Add only as an alias/wrapper if a future Cabal integration requires a distinct executable name. |

### 3. `-c` semantics

| Option | Assessment |
|---|---|
| **Compile-only / per-module artifacts = `--no-link` (chosen)** | True to Rusholme's artifact model (`.rhi` + backend artifacts), no fake C object files, and documents the boundary for Cabal library builds. |
| Emulate GHC `.o`/`.hi` object compilation | Would require an object-code artifact model/ABI incompatible with current per-module IR artifacts and is not needed for the executable smoke. Misleading until the backend/artifact story changes. |

### 4. Probe harness technology

| Option | Assessment |
|---|---|
| **Zig test suite `tests/cabal_probe_test.zig` (chosen)** | Lives in the repo's existing test/build infrastructure, supports `-Dtest-filter` and per-suite steps, uses `std.testing.allocator` leak checks, and can mix pure fixture validators with subprocess integration probes that self-gate on #1029. |
| Shell/Python script | Extra toolchain/dependency in CI, weaker structured parsing tests, no `-Dtest-filter` integration or allocator leak checking. |

---

## Scope and Follow-ups

Known limitations of this design slice, each tracked by a GitHub issue:

1. **GHC-compatible package DB protocol (#1038)**:
   `rhc pkg dump`/`init`/`update`/`register` with `--package-db`/`--global`/
   `--no-user-*` flags and `InstalledPackageInfo`-compatible output (the
   existing store is JSON/human-readable; #650/#651 design).
2. **Cabal upstream patch and `cabal-install` wiring (#1039)**: sub-step A
   compile-validates both companion patches against pristine `Cabal-syntax` +
   `Cabal` library builds with `contrib/cabal/validate-patches.sh` (GHC
   9.12.2 / cabal-install 3.16.1.0). Sub-step B adds the targeted Cabal
   golden driver (`contrib/cabal/golden/`) and reproducible runner
   (`contrib/cabal/validate-golden.sh`) covering `classifyCompilerFlavor`,
   `getImplInfo`, renderer, configure/probe, monitor files, package-DB
   readback and package-tool argv; `validate-golden.sh 3.16 --no-network`
   passes (2026-12-18). Remaining slices: **C** rebuild `cabal-install`
   against the local patched libraries and run an end-to-end
   simple-executable `cabal build` using `compiler: rhc` /
   `with-compiler: <path>` (depends on #1038/#1040); **D** address the
   residual GHC-version branches documented under
   [Residual GHC-version branches](#residual-ghc-version-branches); **E** add
   a path-filtered CI job and upstream/full Cabal tests. Also revisit whether
   a `rhc-pkg` alias is needed.
3. **Explicit `-package-db` path diagnostics (follow-up from #1040/#1050)**:
   Environment-derived package-database paths (`RHC_PACKAGE_PATH`/
   `GHC_PACKAGE_PATH`) are validated eagerly, while explicit `-package-db`
   paths keep #1040's best-effort lookup-miss semantics. Eager validation and
   missing-path/non-directory/single-file diagnostics for explicit
   `-package-db` are tracked in #1059.
4. **Package visibility follow-ups (#1032 → #1045/#1041)**: #1032 enforces
   `-hide-all-packages` / `-package` / `-package-id` / `-this-unit-id` against
   descriptor-backed metadata plus boot-manifest fallback. Duplicate
   names/versions and legacy flat-DB exposure policy are deterministic
   first-match pending #1045; unit-qualified interface identity and package
   registration remain #1041.
5. **Library builds and `-c` integration (#1041)**: implement the RHC library
   build/registration arm and per-module artifact mapping needed by Cabal
   library stanzas; currently only executable `--make` plus documented `-c`
   semantics are in scope.
6. **ROADMAP sync**: add rows for follow-ups #1032 and #1038–#1041 under Phase
   4 (#658) via the project-planning workflow (this change intentionally does
   not edit `ROADMAP.md`/`DESIGN.md`).
7. **Cabal-side golden tests (#1039 slice B)**: implemented in
   `contrib/cabal/golden/` (`rhc-cabal-golden.cabal` + `Main.hs`) and run by
   `contrib/cabal/validate-golden.sh` against patched Cabal/Cabal-syntax
   3.16.1.0 plus a logging `rhc` wrapper. The driver proves `configCompilerEx`/
   `RHC.configure`, `configCompiler`/`configCompilerProgDb`, `getGhcInfo`,
   `getExtensions` and the fixed RHC language list accept the patched flavour
   and probe responses; it also covers flavour parsing/pretty, `rhcImplInfo`/
   `getImplInfo`, renderer/package-DB args, program-DB attributes,
   `ghcInvocation`, `HcPkg` dump/init/recache argv, monitor files,
   `getInstalledPackages` boot `base` readback, wrapper invocation log
   assertions and `configureOptions --rhc`. Validation on 2026-12-18 passes
   with GHC 9.12.2 / cabal-install 3.16.1.0 (`rhc-cabal-golden: PASS`, zero
   warnings in patched modules and golden package). It is deliberately not
   wired into `zig build test`; slices C (rebuild `cabal-install` + end-to-end
   `cabal build`), D (residual GHC-version guards) and E (path-filtered CI
   job / upstream Cabal tests) remain follow-ups under #1039. Re-run
   `validate-golden.sh 3.16 --no-network` after #1033/#1050 or patch changes.
8. **Genuine `.hie` and FFI stub artifact emission**: `-hiedir`/`-stubdir`
   are accepted, validated and recorded with GHC's ordered semantics, but
   remain no-ops until RHC produces HIE files and FFI stubs. Emitting real
   `.hie` files and stubs into those directories is follow-up work once HIE
   support and the FFI bridge (#344) land (tracked in #1071); `flagHie` stays
   `False` until then.

---

## References

- Issue #1030 — Cabal compatibility slice: design doc, patch artifact, probe
  harness.
- Issue #1029 — `rhc` GHC-compatible query flags and driver invocation.
- Issue #1033 — `--make` import chasing and CLI extension union.
- Issue #1034 — ordered output directories and boot-artifact exclusion.
- Issue #1039 — Cabal upstream patches and `cabal-install` wiring.
- Issue #1040 — GHC-compat driver package-database stack flags.
- Issue #1050 — `RHC_PACKAGE_PATH`/`GHC_PACKAGE_PATH` seeding and
  `-no-global-package-db`.
- Issue #658 — Epic: Phase 4 Cabal compatibility.
- Issues/follow-ups: #1032 (visibility/unit-id enforcement), #1038 (`rhc pkg`
  GHC-compatible package DB protocol), #1039 (compile/validate patches and
  `cabal-install` wiring), #1041 (library builds and package registration),
  #1045 (duplicate/flat package DB policy), #1059 (eager explicit
  `-package-db` path validation and diagnostics), #1071 (real HIE/FFI stub
  artifact emission), #344 (FFI bridge).
- `docs/decisions/0008-rhc-internal-package-ecosystem.md` — Phase 4 north-star
  and package-tool naming (`rhc-pkg` vision vs implemented `rhc pkg`).
- `docs/plans/2026-03-31-package-store-design.md` — JSON package store layout.
- `src/packages/pkg_cmd.zig`, `src/packages/store.zig` — current `rhc pkg`
  commands and descriptor/store format.
- `src/main.zig`, `src/cli/` — CLI dispatch and #1029 target surface.
- Cabal sources inspected: tags `Cabal-v3.14.1.0` and `Cabal-v3.16.1.0`,
  `Cabal-syntax/src/Distribution/Compiler.hs`,
  `Cabal/src/Distribution/Simple/{Configure,GHC,GHC/ImplInfo,GHC/Internal,Program/GHC,Program/Builtin,Compiler,Build}.hs`.
