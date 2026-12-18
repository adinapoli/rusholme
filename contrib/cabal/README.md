# Cabal `rhc` compiler-flavour patches

Companion artifact for Rusholme issue #1030 / #658 (Phase 4 Cabal
compatibility). The design decision is
[`docs/decisions/658-cabal-compatibility.md`](../../docs/decisions/658-cabal-compatibility.md);
the executable probe harness is `tests/cabal_probe_test.zig`
(`zig build test-cabal-probe`, also run by `zig build test`).

These patches teach Cabal to recognise `rhc` as a first-class compiler flavour
(`compiler: rhc-0.1` in `cabal.project`), configure it through its query
surface, and drive executable builds through the shared GHC build plumbing.

## Base tags and files

| Patch | Cabal tag | Commit |
|---|---|---|
| `rhc-flavour-3.16.patch` | `Cabal-v3.16.1.0` | `8d1f5a33662be0db0654061fb53fb00e3f4417e0` |
| `rhc-flavour-3.14.patch` | `Cabal-v3.14.1.0` | `269fd808e5d80223a229b6b19edfe6f5b109007a` |

The commit SHAs are peeled from the annotated tag objects. Each patch is
generated from its own pristine checkout of the corresponding tag; the two
Cabal versions differ slightly (for example 3.14 still has `HaskellSuite` and
lacks `configCompiler`/`configCompilerProgDb`, and its `Builtin.ghcProgram`
has no `ignorePackageEnv` post-conf hook), so do not cross-apply them.

## Applying

From the root of a Cabal checkout at the matching tag:

```bash
# Cabal 3.16.1.0
patch -p1 < /path/to/rusholme/contrib/cabal/rhc-flavour-3.16.patch

# Cabal 3.14.1.0
patch -p1 < /path/to/rusholme/contrib/cabal/rhc-flavour-3.14.patch
```

`git apply` also works. Validate without modifying a tree with:

```bash
patch --dry-run -p1 -d <pristine-cabal-tree> < contrib/cabal/rhc-flavour-3.16.patch
```

## Hunk map

Both patches touch the same ten files; 3.14 has fewer hunks in `Configure.hs`
(only `configCompilerEx` exists there) and keeps its `HaskellSuite` dispatch.

| File | Change |
|---|---|
| `Cabal-syntax/src/Distribution/Compiler.hs` | Add `RHC` constructor to `CompilerFlavor`, `classifyCompilerFlavor "rhc" == RHC`, pretty prints as `rhc`, added to `knownCompilerFlavors`. |
| `Cabal/src/Distribution/Simple/RHC.hs` (new) | `configure`, `configureCompiler` (probes `--numeric-version`, `--supported-languages`, `--info` via `GHC.Internal`; constant `compilerLanguages = [(Haskell2010, "-XHaskell2010")]`; `compilerCompat = []`; `AbiTag` from `Project Unit Id` using the 3.14 `stripPrefix` or 3.16 `stripCommonPrefix` idiom), `compilerProgramDb` (specialises `rhcPkgProgram` to the configured `rhc` executable via `rhcPkgProgramFor`, configures tools, registers the configured `rhc` in the `ghcProgram` slot for shared build plumbing), `getInstalledPackages` / `getPackageDBContents` over `HcPkg` using `rhcHcPkgInfo` (skips `UserPackageDB`), RHC-specific `getInstalledPackagesMonitorFiles` (global via `--print-global-package-db`, specific path, no user-DB file), and re-exports `rhcProgram`, `rhcPkgProgram`, `rhcImplInfo`. |
| `Cabal/src/Distribution/Simple/Program/Builtin.hs` | Define and register `rhcProgram` (`--numeric-version`, post-conf unconditionally prepends `-package-env=-`) and `rhcPkgProgram` (key `rhc-pkg`, post-conf prepends the `pkg` subcommand) in `builtinPrograms`, so `--with-rhc`, `--with-rhc-pkg`, `--with-compiler` and `--with-hc-pkg` are honoured and `restoreProgramDb` retains them. |
| `Cabal/src/Distribution/Simple/Program.hs` | Re-export `rhcProgram` and `rhcPkgProgram`. |
| `Cabal/src/Distribution/Simple/Configure.hs` | `RHC` arms in `getInstalledPackages`, `getPackageDBContents`, `getInstalledPackagesMonitorFiles` (calls `RHC.getInstalledPackagesMonitorFiles`), `configCompilerEx`, and (3.16 only) `configCompiler` / `configCompilerProgDb`. |
| `Cabal/src/Distribution/Simple/GHC/ImplInfo.hs` | Export constant `rhcImplInfo` (version-independent; `supportsHaskell2010 = True`, `reportsNoExt = False`, `flagWarnMissingHomeModules = True`, `unitIdForExes = True`, all other capability booleans `False`) and add the `RHC` case to `getImplInfo`. |
| `Cabal/src/Distribution/Simple/Program/GHC.hs` | Allow `RHC` in the `renderGhcOptions` flavour guard so GHC-style option rendering can be reused. |
| `Cabal/src/Distribution/Simple/Compiler.hs` | `ghcSupported` accepts `RHC` (`--info` capability properties, not version-gated). |
| `Cabal/src/Distribution/Simple/Build.hs` | `flavorToProgram RHC = Just rhcProgram`; `buildExe RHC` routes to `GHC.buildExe` (shared executable builder); `buildLib RHC` explicitly fails with `BuildingNotSupportedWithCompiler` (library builds deferred to #1041). |
| `Cabal/Cabal.cabal` | Register `Distribution.Simple.RHC` in `other-modules`. |

`rhcImplInfo` lives once in `GHC.ImplInfo` and is re-exported from
`Distribution.Simple.RHC`; a `rhcVersionImplInfo` function is intentionally not
added because RHC capabilities are constant and independent of the version
number. `reportsNoExt = False` because #1029 emits one line per
`LanguageExtension` without paired `No*`/positive lines, so Cabal synthesises
the complementary polarity.

## Status

- **Uncompiled design artifact.** Both patches were generated against pristine
  tag checkouts and verified with `patch --dry-run -p1` and a real apply plus
  byte-for-byte comparison against the edited trees. They have **not** been
  compiled against Cabal or cabal-install; compiling/validating them against
  real Cabal builds (with `-Wall`), wiring `cabal-install` and addressing the
  residual GHC-version branches below are tracked in #1039.
- Other Cabal modules with exhaustive `CompilerFlavor` cases (e.g.
  `Register.hs`, `Install.hs`, `Haddock.hs`, `PreProcess.hs`) either have
  wildcard fallbacks or belong to the deferred library/registration/repl paths;
  they were deliberately left untouched for a minimal first patch.
- The companion probe harness (`tests/cabal_probe_test.zig`) and design note
  validate the `rhc` CLI query contract (including Haskell `Read` string
  escapes emitted by #1029) and a Cabal-shaped `--make` simple-executable
  smoke test independently of these patches, and self-skip only on the exact
  pre-#1029 clap diagnostic.
- **Residual GHC-version branches** not covered by `rhcImplInfo` (tracked in
  #1039): 3.16 `runGHCWithResponseFile` sees `compilerCompatVersion GHC =
  Nothing` and disables response files (3.14 has no response-file path);
  `renderGhcOptions` still falls back to `-split-objs` (when enabled) and
  `-optc` for C++ options; `GHC/Build/Link.hs` still tests
  `compilerVersion comp < mkVersion [7, 7]` (true for RHC 0.1.0) and deletes
  the target before linking. The simple-executable smoke is unaffected by
  these defaults.

## Scope and limitations

The first slice is **executable-only and boot-store-backed**; do not claim
end-to-end `cabal build` works yet.

- **Libraries / `-c` (#1041)**: library builds and registration are deferred.
  The design maps `-c` to RHC compile-only per-module artifacts without linking
  (`rhc build --no-link`), but Cabal's GHC library path (`-c`, `.o`/`.hi`
  object pipeline, registration) needs explicit RHC handling in `GHC.Build.*`
  and `Register`.
- **Package DB protocol (#1038)**: `rhc pkg` currently has JSON/human-readable
  `list`, `describe`, `install`, `unregister`, `check`; it lacks GHC-compatible
  `dump`/`init`/`update`/`register` and `--package-db`/`--global` flags.
  `RHC.getInstalledPackages` / `getPackageDBContents` use `HcPkg` with
  `rhcHcPkgInfo` (`rhc pkg ...`) and therefore cannot read a populated RHC
  store end-to-end until #1038 lands.
- **Package DB flags (#1040)**: `rhc` implements the GHC package-database
  stack flags `-package-db`, `-clear-package-db`, `-global-package-db`,
  `-user-package-db` and `-no-user-package-db` with sequential stack
  semantics (later entries shadow earlier ones) and the default stack
  `[GlobalPackageDB]` (no implicit user database). Environment-derived stack
  entries (`RHC_PACKAGE_PATH`/`GHC_PACKAGE_PATH`) and `-no-global-package-db`
  remain follow-ups (#1050).
- **Visibility and unit-id enforcement (#1032)**: `-hide-all-packages`,
  `-package`, `-package-id` and `-this-unit-id` are enforced against
  descriptor-backed package databases plus the shared boot manifest fallback:
  hidden packages/unexposed modules diagnose `E019`, unknown packages/unit ids
  `E018`, malformed unit ids `E020`, and collisions `E021`; home `.rhi`
  fingerprints are salted by `-this-unit-id`. `-no-user-package-db` remains
  the #1040 stack-removal/no-op for RHC's implicit user-DB-less default. The
  probe smoke passes `-package base` under `-hide-all-packages`. Duplicate
  version/flat-DB policy remains first-match (#1045), and unit-qualified
  interface identity/registration remains #1041.
- **cabal-install and patch validation (#1039)**: only Cabal-the-library is
  patched. Enabling `compiler: rhc-0.1` in `cabal-install` (compiler
  selection/driver wiring), compiling the patches and adding end-to-end
  `cabal build` coverage are follow-ups.
- **ROADMAP**: rows for follow-ups #1032 and #1038–#1041 still need to be
  added under Phase 4 (#658); that bookkeeping sync is a separate
  project-planning change.
