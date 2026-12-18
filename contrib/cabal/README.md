# Cabal `rhc` compiler-flavour patches

Companion artifact for Rusholme issue #1030 / #658 (Phase 4 Cabal
compatibility). The design decision is
[`docs/decisions/658-cabal-compatibility.md`](../../docs/decisions/658-cabal-compatibility.md);
the executable probe harness is `tests/cabal_probe_test.zig`
(`zig build test-cabal-probe`, also run by `zig build test`).

These patches teach Cabal to recognise `rhc` as a first-class compiler flavour
(`compiler: rhc` in `cabal.project`, optionally with
`with-compiler: <path>`), configure it through its query surface, and drive
executable builds through the shared GHC build plumbing.

`compiler:` is parsed as a `Flag CompilerFlavor` (with an EOF-required
parser), so the project setting is `compiler: rhc`, **not**
`compiler: rhc-0.1`. Cabal derives `CompilerId RHC 0.1.0` from
`rhc --numeric-version`; only `CompilerId`'s own `Parsec`/`Pretty` instance
accepts/produces the `rhc-0.1` identifier.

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

## Validation

Sub-step A of #1039 compile-validates both patches against pristine Cabal tag
trees with GHC 9.12.2 and cabal-install 3.16.1.0 (offline, `-O0`), building
both `Cabal-syntax` and `Cabal` libraries. The reproducible validator is
`contrib/cabal/validate-patches.sh`:

```bash
# Validate both Cabal 3.14.1.0 and 3.16.1.0 (downloads tag tarballs)
contrib/cabal/validate-patches.sh all

# Validate one version offline from the cached hypha sources
contrib/cabal/validate-patches.sh 3.16 --no-network

# Keep the temporary work tree and build logs
contrib/cabal/validate-patches.sh 3.14 --no-network --keep-work
```

The script resolves `GHC` and `CABAL` (defaults `ghc`, `cabal`) to executable
paths and checks both plus `patch` up front (missing executables exit 2). The
printed compiler banner comes from the resolved `GHC`, and the build is run as
`cabal build --offline --with-compiler="<resolved GHC>" -O0
-j${JOBS:-$(nproc)} all`, so the reported compiler is the one actually used.
`--version` prints the script version.

It materialises a pristine tree in a temporary workdir, runs
`patch --dry-run -p1`, applies the patch, writes a `cabal.project` selecting
`Cabal-syntax`/`Cabal` with `active-repositories: none`, builds, reports
warnings in patched modules, and cleans up unless `--keep-work` is passed.
Each fallible step (source materialisation, dry-run, apply, project file) is
checked explicitly: a dry-run or apply failure prints the patch log and exits
nonzero before any build, and missing `--no-network` sources stop immediately
after the source error without attempting patch or build. On build failure it
prints the tail of the build log and saves the full log to
`$TMPDIR/cabal-rhc-validate-<version>.log`.

With `--no-network` it copies the cached hypha sdists (`Cabal-<tag>` /
`Cabal-syntax-<tag>` under `$HYPHA_SOURCE_DIR`, default
`~/.cache/hypha/source`) into git layout, without modifying the cache.
**Offline prerequisite:** the local cabal store must already contain Cabal's
solver dependencies and build tools (notably `alex`). With a clean
`HOME`/isolated `XDG_*` store, `cabal build --offline` fails dependency
resolution with `unknown package: Cabal-syntax:alex:exe.alex`; populate the
store once (online or with the normal `$HOME` store) before using
`--no-network`.

Validation result (2026-12-18): `validate-patches.sh all --no-network` passes
for both versions. The patched modules compile without warnings introduced by
the patches (3.16: zero source warnings; 3.14: only pre-existing upstream
`-Wderiving-typeable` warnings from compiling Cabal 3.14 under GHC 9.12).
The patches were regenerated from pristine git trees and re-checked with
`patch --dry-run -p1` and byte-for-byte `cmp` of the applied tree.

### Golden driver (sub-step B of #1039)

`contrib/cabal/golden/` contains the compiled `rhc-cabal-golden` package
(`rhc-cabal-golden.cabal` + `Main.hs`) for patched Cabal/Cabal-syntax
3.16.1.0 and the `rhc` CLI. `Main.hs` asserts:

- `RHC` flavour parsing, pretty-printing and membership in
  `knownCompilerFlavors`, plus the `compiler:` (`Flag CompilerFlavor`,
  EOF-required) versus `CompilerId` (`rhc-0.1.0`) distinction;
- the constant `rhcImplInfo` table and version-independent `getImplInfo`
  (including for a modified RHC version);
- pure `packageDbArgsDb` stacks and `renderGhcOptions`/`ghcInvocation` flags
  (`--make`, `-O0`, `-fbuilding-cabal-package`, `-hide-all-packages`,
  `-Wmissing-home-modules`, `-this-unit-id`, `-XHaskell2010`, `-outputdir`,
  package-DB stack flags and the `-package-env=-` prefix);
- `RHC.configure`, `Configure.configCompiler`/`configCompilerProgDb`,
  `CompilerId RHC 0.1.0`, empty `compilerCompat`, the fixed
  `Haskell2010` language entry, `compilerProperties`, `unitIdSupported`/
  `backpackSupported` and both `OverloadedStrings` polarities;
- `rhcProgram`/`rhcPkgProgram` registration (`rhc` / `rhc-pkg`), configured
  paths/default args/versions, the configured `rhc` in the `ghcProgram` slot,
  `HcPkg` dump/init/recache argv, monitor files (global/specific
  `package.cache`, no user DB), `getInstalledPackages` parsing the boot `base`
  package, the logging-wrapper invocation lines and `configureOptions --rhc`.

The reproducible runner `contrib/cabal/validate-golden.sh` materialises
pristine `Cabal-v3.16.1.0` (tag tarball or cached hypha sdists), applies
`rhc-flavour-3.16.patch`, builds patched `Cabal-syntax` + `Cabal` and the
golden package offline with cabal in a temporary workdir, then runs the
golden binary under a logging `rhc` wrapper with `RHC_PACKAGE_PATH` and
`GHC_PACKAGE_PATH` stripped from the environment. Usage:

```bash
# Prerequisite: zig build (or pass --rhc /path/to/rhc)
contrib/cabal/validate-golden.sh 3.16 --no-network

# Keep the patched tree, build/golden logs and wrapper invocation log
contrib/cabal/validate-golden.sh 3.16 --no-network --keep-work

# Explicit rhc binary
contrib/cabal/validate-golden.sh --no-network --rhc ./zig-out/bin/rhc
```

`GHC`, `CABAL`, `RHC` (default `<repo>/zig-out/bin/rhc`), `JOBS` and
`HYPHA_SOURCE_DIR` are resolved/read like `validate-patches.sh`; missing
executables or an `rhc` whose `--print-global-package-db` boot store is absent
exit 2 with `zig build` guidance. `--version` prints the script version;
an optional positional `3.16` is accepted (3.14 is rejected because the golden
driver targets 3.16.1.0 only). Failures print the relevant log tail, save the
full build/golden/invocation logs to
`$TMPDIR/cabal-rhc-validate-golden.log`, preserve the workdir only with
`--keep-work`, and never print `PASSED`. Like `validate-patches.sh
--no-network`, offline builds require the local cabal store to be populated
(notably `alex`).

Golden validation result (2026-12-18): `validate-golden.sh 3.16 --no-network`
passes against GHC 9.12.2 / cabal-install 3.16.1.0 and `rhc 0.1.0`
(`rhc-cabal-golden: PASS`; zero warnings in patched modules and the golden
package). Rebuilding `cabal-install` and an end-to-end `cabal build`
(slice C), residual GHC-version guards (slice D), and a path-filtered CI job /
upstream Cabal test suite (slice E) remain follow-ups under #1039.

## Hunk map

Both patches touch the same eleven files; 3.14 has fewer hunks in `Configure.hs`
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
| `Cabal/src/Distribution/Simple/Setup/Config.hs` | Add `(Flag RHC, ([], ["rhc"]), "compile with RHC")` to `configureOptions`'s `choiceOpt`, so `commandShowOptions` and the Setup `configure` round-trip emit/accept `--rhc` instead of falling back to GHC. |
| `Cabal/Cabal.cabal` | Register `Distribution.Simple.RHC` in `other-modules`. |

`rhcImplInfo` lives once in `GHC.ImplInfo` and is re-exported from
`Distribution.Simple.RHC`; a `rhcVersionImplInfo` function is intentionally not
added because RHC capabilities are constant and independent of the version
number. `reportsNoExt = False` because #1029 emits one line per
`LanguageExtension` without paired `No*`/positive lines, so Cabal synthesises
the complementary polarity.

## Status

- **Compile-validated (sub-step A of #1039) and golden-validated (sub-step B
  of #1039).** Both patches apply cleanly to pristine tag checkouts
  (`patch --dry-run -p1` plus applied-tree `cmp`) and build patched
  `Cabal-syntax` + `Cabal` libraries under GHC 9.12.2 / cabal-install
  3.16.1.0 with the validator above. Slice B's compiled `rhc-cabal-golden`
  driver (`contrib/cabal/golden/`, run by `validate-golden.sh`) also passes
  against patched 3.16.1.0 and `rhc 0.1.0`, covering flavour/impl-info/
  rendering, configure/probe results, package-DB readback/monitor files,
  `rhc pkg` argv and `configureOptions --rhc`. They have **not** been
  exercised by upstream Cabal unit tests or a rebuilt `cabal-install`;
  `cabal-install` rebuild + e2e (C), residual GHC-version guards (D) and
  CI/full test suite (E) remain follow-ups under #1039.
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
  #1039 slice D): 3.16 `runGHCWithResponseFile` sees `compilerCompatVersion GHC =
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
- **Package DB flags (#1040, #1050)**: `rhc` implements the GHC
  package-database stack flags `-package-db`, `-clear-package-db`,
  `-global-package-db`, `-user-package-db`, `-no-user-package-db` and
  `-no-global-package-db` with sequential stack semantics (later entries
  shadow earlier ones) and the default stack `[GlobalPackageDB]` (no implicit
  user database). The stack is seeded from `RHC_PACKAGE_PATH`, falling back to
  `GHC_PACKAGE_PATH` (top-to-bottom entries, trailing separator appends the
  default global DB, POSIX empty components map to `.`); env-derived paths are
  validated eagerly with structured diagnostics, while explicit `-package-db`
  paths keep best-effort lookup-miss semantics (eager validation tracked in
  #1059). Env entries are specific
  artifact-directory paths (not `package.conf.d`, which remains #1038), and
  `-clear-package-db` clears them and their validation metadata.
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
- **cabal-install and end-to-end validation (#1039)**: Cabal-the-library is
  patched, compile-validated (slice A) and golden-validated (slice B) here,
  but `cabal-install` is not rebuilt. Rebuilding `cabal-install` with
  `compiler: rhc` (compiler selection/driver wiring) and end-to-end
  `cabal build` coverage (slice C), residual guards (slice D) and CI/full
  Cabal tests (slice E) are follow-ups.
- **ROADMAP**: rows for follow-ups #1032 and #1038–#1041 still need to be
  added under Phase 4 (#658); that bookkeeping sync is a separate
  project-planning change.
