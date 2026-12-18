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
package).

### End-to-end cabal-install rebuild (sub-step C of #1039)

`contrib/cabal/validate-e2e.sh` rebuilds `cabal-install` 3.16.1.0 against the
locally patched `Cabal-syntax` + `Cabal` libraries and runs a real
`cabal build` of the fixture package `contrib/cabal/e2e/`
(`rhc-cabal-e2e.cabal` + `app/Main.hs`) with `compiler: rhc` and
`with-compiler: <logging wrappers>`. The fixture depends on the boot store's
`base-0.1.0`.

```bash
# Prerequisite: zig build (or pass --rhc /path/to/rhc)
contrib/cabal/validate-e2e.sh 3.16 --no-network

# Keep the patched Cabal tree, rebuild logs, fixture workdir and wrapper log
contrib/cabal/validate-e2e.sh 3.16 --no-network --keep-work

# Explicit rhc binary
contrib/cabal/validate-e2e.sh --no-network --rhc ./zig-out/bin/rhc
```

The script materialises pristine `Cabal-v3.16.1.0` from cached hypha sources
(or the GitHub tag tarball without `--no-network`), applies
`rhc-flavour-3.16.patch`, copies the third-party sources needed for the
`cabal-install` closure from `$HYPHA_SOURCE_DIR` (the original seven packages
plus `cryptohash-sha256-0.11.102.1`, `tar-0.7.1.0` and
`directory-ospath-streaming-0.3`, allowing `cryptohash-sha256:base/bytestring`
and pinning `network`, `unordered-containers` and `file-io` to the versions
present in the local cabal store), and writes a rebuild `cabal.project` with
`allow-newer`, `-native-dns` disabled for `cabal-install` and
`+Cabal-syntax` enabled for `hackage-security`. The host rebuild uses an
isolated `CABAL_DIR` whose `store-dir` is the read-only host store and whose
`remote-repo-cache` symlinks the host's `01-index.*` cache files; no store
entries or cache files are modified. Offline prerequisites are a populated
`~/.cabal/store` and package index cache (`HOST_CABAL_STORE` /
`HOST_CABAL_INDEX` override), in addition to the hypha sources.

The rebuilt binary is then used to build `exe:rhc-cabal-e2e` under a separate
isolated `CABAL_DIR` and a logging `rhc` wrapper with `RHC_PACKAGE_PATH` and
`GHC_PACKAGE_PATH` stripped. The script asserts:

- the rebuild planned local inplace `Cabal-syntax`, `Cabal` and
  `cabal-install` (no `requires download & build` entries) and reports no
  warnings in patched modules;
- wrapper invocations include the RHC probes (`--numeric-version`,
  `-package-env=- --supported-languages`, `-package-env=- --info`,
  `--print-global-package-db`, `--print-libdir`), `pkg dump --global -v0`,
  `pkg init` (exercising the `Register.createPackageDB` RHC arm), and a
  `--make` driver call with `-o`, `-this-unit-id` and `-package-id base-0.1.0`;
- no `Setup.hs` compilation occurs (Cabal uses the internal Setup method for
  `build-type: Simple`);
- the built executable exits 0 and its stdout (`rhc-cabal-e2e\n`) equals a
  host-GHC-compiled reference binary.

`GHC`, `CABAL`, `RHC` (default `<repo>/zig-out/bin/rhc`), `JOBS`,
`HYPHA_SOURCE_DIR`, `HOST_CABAL_STORE` and `HOST_CABAL_INDEX` are resolved like
`validate-golden.sh`; missing executables, an absent RHC boot store, bad
arguments or missing host store/index prerequisites exit 2, while patch,
source, rebuild, fixture-build and assertion failures exit 1 with logs saved
to `$TMPDIR/cabal-rhc-validate-e2e.log` and no `PASSED` line. The workdir is
removed unless `--keep-work` is given; `--version` prints the script version.

End-to-end validation result (2026-12-18): `validate-e2e.sh 3.16 --no-network`
passes against GHC 9.12.2 / cabal-install 3.16.1.0 and `rhc 0.1.0`:
rebuild `cabal-install` succeeded inplace, `cabal build` with `compiler: rhc`
produced the fixture executable, and its output matched the GHC reference.
The fixture build exercised `Register.hs`'s RHC arms for
`createPackageDB`/`initPackageDB` and `withHcPkg` via `rhc pkg init` and
`rhc pkg dump --package-db=...`. Residual GHC-version guards (slice D),
CI/full Cabal tests (slice E), and review follow-ups #1062 (empty-patch
validator guard) and #1069 (golden cleanup) remain open.

## Hunk map

Both patches touch the same thirteen files; 3.14 has fewer hunks in
`Configure.hs` (only `configCompilerEx` exists there) and keeps its
`HaskellSuite` dispatch (and lacks `gppProgram` in
`GHC/Internal.configureToolchain`).

| File | Change |
|---|---|
| `Cabal-syntax/src/Distribution/Compiler.hs` | Add `RHC` constructor to `CompilerFlavor`, `classifyCompilerFlavor "rhc" == RHC`, pretty prints as `rhc`, added to `knownCompilerFlavors`. |
| `Cabal/src/Distribution/Simple/RHC.hs` (new) | `configure`, `configureCompiler` (probes `--numeric-version`, `--supported-languages`, `--info` via `GHC.Internal`; constant `compilerLanguages = [(Haskell2010, "-XHaskell2010")]`; `compilerCompat = []`; `AbiTag` from `Project Unit Id` using the 3.14 `stripPrefix` or 3.16 `stripCommonPrefix` idiom), `compilerProgramDb` (specialises `rhcPkgProgram` to the configured `rhc` executable via `rhcPkgProgramFor`, configures tools through `GHC.Internal.configureToolchainForRHC` so no C probe is run through `rhc`, registers the configured `rhc` in the `ghcProgram` slot for shared build plumbing), `getInstalledPackages` / `getPackageDBContents` over `HcPkg` using `rhcHcPkgInfo` (skips `UserPackageDB`), RHC-specific `getInstalledPackagesMonitorFiles` (global via `--print-global-package-db`, specific path, no user-DB file), and exports `rhcProgram`, `rhcPkgProgram`, `rhcImplInfo`, `rhcHcPkgInfo`. |
| `Cabal/src/Distribution/Simple/Program/Builtin.hs` | Define and register `rhcProgram` (`--numeric-version`, post-conf unconditionally prepends `-package-env=-`) and `rhcPkgProgram` (key `rhc-pkg`, post-conf prepends the `pkg` subcommand) in `builtinPrograms`, so `--with-rhc`, `--with-rhc-pkg`, `--with-compiler` and `--with-hc-pkg` are honoured and `restoreProgramDb` retains them. |
| `Cabal/src/Distribution/Simple/Program.hs` | Re-export `rhcProgram` and `rhcPkgProgram`. |
| `Cabal/src/Distribution/Simple/Configure.hs` | `RHC` arms in `getInstalledPackages`, `getPackageDBContents`, `getInstalledPackagesMonitorFiles` (calls `RHC.getInstalledPackagesMonitorFiles`), `configCompilerEx`, and (3.16 only) `configCompiler` / `configCompilerProgDb`. |
| `Cabal/src/Distribution/Simple/GHC/ImplInfo.hs` | Export constant `rhcImplInfo` (version-independent; `supportsHaskell2010 = True`, `reportsNoExt = False`, `flagWarnMissingHomeModules = True`, `unitIdForExes = True`, all other capability booleans `False`) and add the `RHC` case to `getImplInfo`. |
| `Cabal/src/Distribution/Simple/GHC/Internal.hs` | Factor `configureToolchain` through `configureToolchainImpl probeLdX` and export `configureToolchainForRHC` (`probeLdX = False`), skipping the `ld -x` probe that compiles and links a C file via the Haskell compiler; RHC's `-c` is Haskell compile-only and cannot run that C probe. |
| `Cabal/src/Distribution/Simple/Register.hs` | Import `Distribution.Simple.RHC`; add `RHC` arms to `createPackageDB` (`HcPkg.init (RHC.rhcHcPkgInfo progdb) ...`) and `withHcPkg` (`f (RHC.rhcHcPkgInfo progdb)`); keep `registerPackage` explicitly unsupported for `RHC` with the #1041 registration follow-up comment. |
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

- **Compile-validated (sub-step A of #1039), golden-validated (sub-step B
  of #1039) and end-to-end validated with rebuilt `cabal-install` (sub-step C
  of #1039).** Both patches apply cleanly to pristine tag checkouts
  (`patch --dry-run -p1` plus applied-tree `cmp`) and build patched
  `Cabal-syntax` + `Cabal` libraries under GHC 9.12.2 / cabal-install
  3.16.1.0 with the validator above. Slice B's compiled `rhc-cabal-golden`
  driver (`contrib/cabal/golden/`, run by `validate-golden.sh`) also passes
  against patched 3.16.1.0 and `rhc 0.1.0`, covering flavour/impl-info/
  rendering, configure/probe results, package-DB readback/monitor files,
  `rhc pkg` argv and `configureOptions --rhc`. Slice C's
  `validate-e2e.sh 3.16 --no-network` rebuilds `cabal-install`, builds and
  runs the `compiler: rhc` fixture, and passes against the same toolchain
  (2026-12-18). They have **not** been exercised by upstream Cabal unit tests;
  residual GHC-version guards (slice D) and CI/full test suite (slice E)
  remain follow-ups under #1039. Review follow-ups #1062 (patch-validator
  empty-file guard) and #1069 (golden runner/driver cleanup) are still open.
- Other Cabal modules with exhaustive `CompilerFlavor` cases (e.g.
  `Install.hs`, `Haddock.hs`, `PreProcess.hs`) either have wildcard fallbacks
  or belong to the deferred library/registration/repl paths; they were
  deliberately left untouched for a minimal first patch. `Register.hs` is
  patched only for package-DB creation/lookup via `rhcHcPkgInfo`;
  `registerPackage` remains explicitly unsupported for RHC until #1041.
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

The scope is **executable-only and boot-store-backed**: a simple executable
`cabal build` with `compiler: rhc` works end-to-end through the rebuilt
patched `cabal-install` (slice C), while library builds, Custom/Hooks setup,
3.14 end-to-end coverage and full Cabal test suites remain deferred.

- **Libraries / `-c` (#1041)**: library builds and registration are deferred.
  The design maps `-c` to RHC compile-only per-module artifacts without linking
  (`rhc build --no-link`), but Cabal's GHC library path (`-c`, `.o`/`.hi`
  object pipeline, registration) needs explicit RHC handling in `GHC.Build.*`
  and `Register`.
- **Package DB protocol (#1038, landed)**: `rhc pkg` now implements the
  GHC-compatible `dump`/`init`/`update`/`register` protocol subset with
  `--package-db=...`/`--global` flags. `RHC.getInstalledPackages` /
  `getPackageDBContents` use `HcPkg` with `rhcHcPkgInfo` (`rhc pkg ...`);
  slice C exercises `rhc pkg dump --global -v0`, `rhc pkg dump
  --package-db=...`, and `rhc pkg init` end-to-end. Library registration
  through `registerPackage` remains deferred to #1041.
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
  patched, compile-validated (slice A), golden-validated (slice B), and slice
  C rebuilds `cabal-install` 3.16.1.0 offline and validates a real simple
  executable `cabal build` with `compiler: rhc` against a GHC reference. The
  end-to-end rebuild uses cached/offline deps with `-native-dns` disabled;
  default-flag `native-dns`/`resolv` coverage belongs to slice E. Residual
  GHC-version guards (slice D) and CI/full Cabal tests (slice E) remain
  follow-ups under #1039.
- **ROADMAP**: rows for follow-ups #1032 and #1038–#1041 still need to be
  added under Phase 4 (#658); that bookkeeping sync is a separate
  project-planning change.
