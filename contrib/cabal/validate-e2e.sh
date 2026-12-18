#!/usr/bin/env bash
# Rebuild cabal-install 3.16.1.0 against the patched Cabal sources and run an
# end-to-end `cabal build` of a simple executable with `compiler: rhc`.
#
# Usage: contrib/cabal/validate-e2e.sh [3.16] [--no-network] [--keep-work] [--rhc PATH] [--version]
#
# Environment: JOBS (default: nproc), HYPHA_SOURCE_DIR (default:
# ~/.cache/hypha/source), CABAL (default: cabal), GHC (default: ghc),
# RHC (default: <repo>/zig-out/bin/rhc), HOST_CABAL_STORE (default:
# ~/.cabal/store), HOST_CABAL_INDEX (default: ~/.cabal/packages/hackage.haskell.org).
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
REPO_ROOT=$(cd "$SCRIPT_DIR/../.." && pwd)
PATCH_FILE="$SCRIPT_DIR/rhc-flavour-3.16.patch"
FIXTURE_SRC_DIR="$SCRIPT_DIR/e2e"
HYPHA_SOURCE_DIR="${HYPHA_SOURCE_DIR:-$HOME/.cache/hypha/source}"
CABAL="${CABAL:-cabal}"
GHC="${GHC:-ghc}"
JOBS="${JOBS:-$(nproc 2>/dev/null || echo 4)}"
RHC="${RHC:-$REPO_ROOT/zig-out/bin/rhc}"
HOST_CABAL_STORE="${HOST_CABAL_STORE:-$HOME/.cabal/store}"
if [ -z "${HOST_CABAL_INDEX:-}" ]; then
    if [ -d "$HOME/.cabal/packages/hackage.haskell.org" ]; then
        HOST_CABAL_INDEX="$HOME/.cabal/packages/hackage.haskell.org"
    else
        HOST_CABAL_INDEX="$HOME/.cache/cabal/packages/hackage.haskell.org"
    fi
fi

version=3.16
keep_work=0
no_network=0
rhc_arg=""
rhc_set=0

usage() {
    sed -n '2,10p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'
}

while [ "$#" -gt 0 ]; do
    arg="$1"
    case "$arg" in
        3.16)
            version="$arg"
            shift
            ;;
        3.14)
            echo "validate-e2e: unsupported Cabal version '$arg'; the end-to-end runner targets 3.16.1.0 only" >&2
            exit 2
            ;;
        --keep-work)
            keep_work=1
            shift
            ;;
        --no-network)
            no_network=1
            shift
            ;;
        --rhc)
            if [ "$#" -lt 2 ]; then
                echo "validate-e2e: --rhc requires a path argument" >&2
                usage >&2
                exit 2
            fi
            rhc_arg="$2"
            rhc_set=1
            shift 2
            ;;
        --rhc=*)
            rhc_arg="${arg#--rhc=}"
            rhc_set=1
            shift
            ;;
        --version)
            echo "validate-e2e 1.0"
            exit 0
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            echo "validate-e2e: unknown argument: $arg" >&2
            usage >&2
            exit 2
            ;;
    esac
done

if [ "$rhc_set" -eq 1 ]; then
    RHC="$rhc_arg"
fi

# Resolve a command name or path to an absolute executable path so that the
# version banner and the compiler passed to cabal refer to the same binary.
resolve_executable() {
    local name="$1" path
    path=$(command -v -- "$name" 2>/dev/null) || return 1
    if [ ! -x "$path" ]; then
        return 1
    fi
    case "$path" in
        /*) ;;
        */*) path="$(cd "$(dirname -- "$path")" && pwd)/$(basename -- "$path")" ;;
    esac
    printf '%s\n' "$path"
}

if ! CABAL_PATH=$(resolve_executable "$CABAL"); then
    echo "validate-e2e: '$CABAL' not found; put GHC/cabal on PATH (e.g. export PATH=\"\$HOME/.ghcup/bin:\$PATH\")" >&2
    exit 2
fi
if ! GHC_PATH=$(resolve_executable "$GHC"); then
    echo "validate-e2e: '$GHC' not found; put GHC/cabal on PATH (e.g. export PATH=\"\$HOME/.ghcup/bin:\$PATH\")" >&2
    exit 2
fi
if ! RHC_PATH=$(resolve_executable "$RHC"); then
    echo "validate-e2e: '$RHC' not found or not executable; run 'zig build' to build zig-out/bin/rhc or pass --rhc PATH" >&2
    exit 2
fi
if ! command -v patch >/dev/null 2>&1; then
    echo "validate-e2e: 'patch' not found" >&2
    exit 2
fi

if ! GHC_VERSION=$("$GHC_PATH" --version); then
    echo "validate-e2e: failed to run '$GHC' --version" >&2
    exit 2
fi
if ! CABAL_VERSION=$("$CABAL_PATH" --version | sed -n '1p'); then
    echo "validate-e2e: failed to run '$CABAL' --version" >&2
    exit 2
fi

if ! RHC_GLOBAL_DB=$("$RHC_PATH" --print-global-package-db 2>/dev/null); then
    echo "validate-e2e: '$RHC_PATH --print-global-package-db' failed" >&2
    exit 2
fi
if [ -z "$RHC_GLOBAL_DB" ] || [ ! -d "$RHC_GLOBAL_DB" ]; then
    echo "validate-e2e: rhc global package database '$RHC_GLOBAL_DB' does not exist; run 'zig build' to populate zig-out/lib/rhc-store" >&2
    exit 2
fi

if [ ! -f "$PATCH_FILE" ]; then
    echo "validate-e2e: missing patch $PATCH_FILE" >&2
    echo "validate-e2e: FAILED" >&2
    exit 1
fi
if [ ! -s "$PATCH_FILE" ]; then
    echo "validate-e2e: patch $PATCH_FILE is empty" >&2
    echo "validate-e2e: FAILED" >&2
    exit 1
fi
if [ ! -f "$FIXTURE_SRC_DIR/rhc-cabal-e2e.cabal" ] || [ ! -f "$FIXTURE_SRC_DIR/app/Main.hs" ]; then
    echo "validate-e2e: fixture package missing in $FIXTURE_SRC_DIR" >&2
    echo "validate-e2e: FAILED" >&2
    exit 1
fi
if [ ! -d "$HOST_CABAL_STORE" ]; then
    echo "validate-e2e: host cabal store '$HOST_CABAL_STORE' does not exist; populate it before using --no-network" >&2
    exit 2
fi
if [ ! -f "$HOST_CABAL_INDEX/01-index.cache" ] || { [ ! -f "$HOST_CABAL_INDEX/01-index.tar" ] && [ ! -f "$HOST_CABAL_INDEX/01-index.tar.gz" ]; }; then
    echo "validate-e2e: host cabal package index cache not found in '$HOST_CABAL_INDEX'" >&2
    echo "validate-e2e: offline rebuild requires 01-index.cache and 01-index.tar(.gz) from 'cabal update'" >&2
    exit 2
fi

echo "validate-e2e: $GHC_VERSION"
echo "validate-e2e: $CABAL_VERSION"
echo "validate-e2e: rhc=$RHC_PATH"
echo "validate-e2e: jobs=$JOBS"

WORKDIR=$(mktemp -d "${TMPDIR:-/tmp}/cabal-rhc-validate-e2e.XXXXXX")
WORKDIR=$(cd "$WORKDIR" && pwd -P)
cleanup() {
    if [ "$keep_work" -eq 1 ]; then
        echo "validate-e2e: kept workdir $WORKDIR"
    else
        rm -rf "$WORKDIR" || true
    fi
}
trap cleanup EXIT

case "$WORKDIR" in
    *[[:space:]]*)
        echo "validate-e2e: workdir path must not contain whitespace: $WORKDIR" >&2
        exit 2
        ;;
esac

save_failure_logs() {
    local saved="${TMPDIR:-/tmp}/cabal-rhc-validate-e2e.log" f
    {
        for f in dryrun.log apply.log validate-build.log rebuild.log fixture-build.log rhc-invocations.log ghc-ref.log fixture-run.log; do
            if [ -f "$WORKDIR/$f" ]; then
                echo "=== $f ==="
                cat "$WORKDIR/$f"
            fi
        done
    } >"$saved" 2>/dev/null || true
    if [ -f "$saved" ]; then
        echo "validate-e2e: full logs saved to $saved" >&2
    fi
}

fail_e2e() {
    echo "validate-e2e: $*" >&2
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
}

# Populate $WORKDIR with a pristine git-layout Cabal-v3.16.1.0 tree (Cabal,
# Cabal-syntax, cabal-install-solver, cabal-install).
materialize_tree() {
    local tag="Cabal-v3.16.1.0"
    local tarball="$WORKDIR/$tag.tar.gz"
    local dest="$WORKDIR"
    if [ "$no_network" -eq 0 ]; then
        echo "validate-e2e: fetching $tag tarball"
        if curl -fsSL --retry 2 --max-time 120 \
            "https://github.com/haskell/cabal/archive/refs/tags/$tag.tar.gz" \
            -o "$tarball"; then
            if ! tar -xzf "$tarball" -C "$dest" --strip-components=1; then
                echo "validate-e2e: failed to extract $tarball" >&2
                rm -f "$tarball" || true
                return 1
            fi
            rm -f "$tarball" || true
            return 0
        fi
        rm -f "$tarball" || true
        echo "validate-e2e: download failed; falling back to hypha cache" >&2
    fi

    local pkg src
    for pkg in Cabal Cabal-syntax cabal-install-solver cabal-install; do
        src="$HYPHA_SOURCE_DIR/${pkg}-3.16.1.0"
        if [ ! -d "$src" ]; then
            echo "validate-e2e: no source available (network disabled and cache missing: $src)" >&2
            return 1
        fi
        if ! cp -R "$src" "$dest/$pkg"; then
            echo "validate-e2e: failed to copy $src" >&2
            return 1
        fi
    done
    echo "validate-e2e: using cached hypha sources ($HYPHA_SOURCE_DIR)"
    return 0
}

THIRD_PARTY_SRCS=(
    HTTP-4000.5.0
    open-browser-0.5.0.0
    echo-0.1.4
    edit-distance-0.2.2.1
    regex-posix-0.96.0.2
    hackage-security-0.6.3.3
    ed25519-0.0.5.0
    cryptohash-sha256-0.11.102.1
    tar-0.7.1.0
    directory-ospath-streaming-0.3
)

# Paths touched by the patch (for warning attribution).
patched_modules_re='Distribution/Simple/(RHC|Register)\.hs|Distribution/Compiler\.hs|Distribution/Simple/Setup/Config\.hs|Distribution/Simple/(Configure|Compiler|Build|Program|Program/Builtin|Program/GHC|GHC/ImplInfo|GHC/Internal)\.hs'

if ! materialize_tree; then
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
fi

echo "validate-e2e: dry-run patch"
if ! patch --dry-run -p1 -d "$WORKDIR" <"$PATCH_FILE" >"$WORKDIR/dryrun.log" 2>&1; then
    echo "validate-e2e: PATCH DRY-RUN FAILED ($PATCH_FILE)" >&2
    cat "$WORKDIR/dryrun.log" >&2 || true
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
fi

echo "validate-e2e: apply patch"
if ! patch -p1 -d "$WORKDIR" <"$PATCH_FILE" >"$WORKDIR/apply.log" 2>&1; then
    echo "validate-e2e: PATCH APPLY FAILED ($PATCH_FILE)" >&2
    cat "$WORKDIR/apply.log" >&2 || true
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
fi

if ! mkdir -p "$WORKDIR/third-party"; then
    fail_e2e "failed to create $WORKDIR/third-party"
fi
for pkg in "${THIRD_PARTY_SRCS[@]}"; do
    src="$HYPHA_SOURCE_DIR/$pkg"
    if [ ! -d "$src" ]; then
        fail_e2e "missing third-party source $src (needed for offline cabal-install rebuild)"
    fi
    if ! cp -R "$src" "$WORKDIR/third-party/$pkg"; then
        fail_e2e "failed to copy third-party source $src"
    fi
done

if ! printf '%s\n' \
    'packages: Cabal-syntax Cabal cabal-install-solver cabal-install' \
    '          third-party/HTTP-4000.5.0' \
    '          third-party/open-browser-0.5.0.0' \
    '          third-party/echo-0.1.4' \
    '          third-party/edit-distance-0.2.2.1' \
    '          third-party/regex-posix-0.96.0.2' \
    '          third-party/hackage-security-0.6.3.3' \
    '          third-party/ed25519-0.0.5.0' \
    '          third-party/cryptohash-sha256-0.11.102.1' \
    '          third-party/tar-0.7.1.0' \
    '          third-party/directory-ospath-streaming-0.3' \
    'active-repositories: none' \
    'tests: False' \
    'benchmarks: False' \
    'allow-newer: cabal-install:HTTP, cabal-install:open-browser, ed25519:bytestring, ed25519:ghc-prim, cryptohash-sha256:base, cryptohash-sha256:bytestring' \
    'constraints: network <= 3.2.9.0, unordered-containers == 0.2.21, file-io == 0.1.5' \
    'package hackage-security' \
    '  flags: +Cabal-syntax' \
    'package cabal-install' \
    '  flags: -native-dns' >"$WORKDIR/cabal.project"; then
    fail_e2e "failed to write $WORKDIR/cabal.project"
fi

# Isolated cabal home for the host rebuild: read the host store, and symlink
# the host package-index cache files into the temporary remote-repo-cache so
# --offline solving sees installed store packages without mutating the cache.
HOST_CABAL_HOME="$WORKDIR/cabal-host-home"
if ! mkdir -p "$HOST_CABAL_HOME/packages/hackage.haskell.org" "$HOST_CABAL_HOME/logs"; then
    fail_e2e "failed to create $HOST_CABAL_HOME"
fi
if ! printf '%s\n' \
    'repository hackage.haskell.org' \
    '  url: http://hackage.haskell.org/' \
    "store-dir: $HOST_CABAL_STORE" \
    "remote-repo-cache: $HOST_CABAL_HOME/packages" \
    "logs-dir: $HOST_CABAL_HOME/logs" >"$HOST_CABAL_HOME/config"; then
    fail_e2e "failed to write $HOST_CABAL_HOME/config"
fi
HOST_INDEX_ABS=$(cd "$HOST_CABAL_INDEX" && pwd -P)
for f in 01-index.cache 01-index.tar 01-index.tar.gz 01-index.tar.idx 01-index.timestamp root.json; do
    if [ -e "$HOST_INDEX_ABS/$f" ]; then
        if ! ln -s "$HOST_INDEX_ABS/$f" "$HOST_CABAL_HOME/packages/hackage.haskell.org/$f"; then
            fail_e2e "failed to link index cache file $HOST_INDEX_ABS/$f"
        fi
    fi
done

REBUILD_LOG="$WORKDIR/rebuild.log"
echo "validate-e2e: rebuilding patched Cabal-syntax + Cabal + cabal-install (log: $REBUILD_LOG)"
rc=0
(
    cd "$WORKDIR" &&
    env -u RHC_PACKAGE_PATH -u GHC_PACKAGE_PATH CABAL_DIR="$HOST_CABAL_HOME" \
        "$CABAL_PATH" build --offline --with-compiler="$GHC_PATH" -O0 -j"$JOBS" \
        cabal-install:exe:cabal
) >"$REBUILD_LOG" 2>&1 || rc=$?

warnings=$(grep -cE '(^|[^[:alnum:]_])[Ww]arning:' "$REBUILD_LOG" 2>/dev/null || true)
warnings=${warnings:-0}
patched_warnings=$(grep -E '(^|[^[:alnum:]_])[Ww]arning:' "$REBUILD_LOG" 2>/dev/null | grep -E "$patched_modules_re" || true)
echo "validate-e2e: rebuild warnings total=$warnings"
if [ -n "$patched_warnings" ]; then
    echo "validate-e2e: warnings in patched modules:"
    printf '%s\n' "$patched_warnings"
else
    echo "validate-e2e: no warnings in patched modules"
fi

if [ "$rc" -ne 0 ]; then
    echo "validate-e2e: REBUILD FAILED (exit $rc)" >&2
    tail -80 "$REBUILD_LOG" >&2 || true
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit "$rc"
fi
if grep -Fq 'requires download & build' "$REBUILD_LOG"; then
    echo "validate-e2e: rebuild plan unexpectedly requires downloading packages (expected offline/inplace only)" >&2
    grep -F 'requires download & build' "$REBUILD_LOG" >&2 || true
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
fi
for needle in \
    'Cabal-syntax-3.16.1.0 (lib) (first run)' \
    'Cabal-3.16.1.0 (lib) (first run)' \
    'cabal-install-3.16.1.0 (exe:cabal) (first run)'; do
    if ! grep -Fq -- "$needle" "$REBUILD_LOG"; then
        echo "validate-e2e: rebuild log missing local inplace plan line: $needle" >&2
        tail -60 "$REBUILD_LOG" >&2 || true
        save_failure_logs
        echo "validate-e2e: FAILED" >&2
        exit 1
    fi
done

REBUILT_CABAL=""
if REBUILT_CABAL=$(cd "$WORKDIR" && env CABAL_DIR="$HOST_CABAL_HOME" \
    "$CABAL_PATH" list-bin --offline -O0 --with-compiler="$GHC_PATH" cabal-install:exe:cabal 2>>"$REBUILD_LOG"); then
    REBUILT_CABAL=$(printf '%s\n' "$REBUILT_CABAL" | tail -n 1)
else
    REBUILT_CABAL=""
fi
if [ -z "$REBUILT_CABAL" ] || [ ! -x "$REBUILT_CABAL" ]; then
    REBUILT_CABAL=$(find "$WORKDIR/dist-newstyle" -type f -name cabal -path '*/x/cabal/*' -perm -u+x 2>/dev/null | head -n 1 || true)
fi
if [ -z "$REBUILT_CABAL" ] || [ ! -x "$REBUILT_CABAL" ]; then
    echo "validate-e2e: failed to locate rebuilt cabal executable" >&2
    tail -60 "$REBUILD_LOG" >&2 || true
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
fi
echo "validate-e2e: rebuilt cabal=$REBUILT_CABAL"

FIXTURE_DIR="$WORKDIR/fixture"
if ! cp -R "$FIXTURE_SRC_DIR" "$FIXTURE_DIR"; then
    fail_e2e "failed to copy fixture into $FIXTURE_DIR"
fi

WRAPPER="$WORKDIR/rhc-wrapper"
INVOCATION_LOG="$WORKDIR/rhc-invocations.log"
: >"$INVOCATION_LOG"
{
    printf '#!/usr/bin/env bash\n'
    printf 'set -euo pipefail\n'
    printf 'printf "%%s\\n" "$*" >> %q\n' "$INVOCATION_LOG"
    printf 'exec %q "$@"\n' "$RHC_PATH"
} >"$WRAPPER"
chmod +x "$WRAPPER"

if ! printf '%s\n' \
    'packages: .' \
    'active-repositories: none' \
    'compiler: rhc' \
    "with-compiler: $WRAPPER" >"$FIXTURE_DIR/cabal.project"; then
    fail_e2e "failed to write $FIXTURE_DIR/cabal.project"
fi

FIXTURE_CABAL_HOME="$WORKDIR/cabal-home"
if ! mkdir -p "$FIXTURE_CABAL_HOME"; then
    fail_e2e "failed to create $FIXTURE_CABAL_HOME"
fi
FIXTURE_BUILD_LOG="$WORKDIR/fixture-build.log"
echo "validate-e2e: building fixture executable with compiler: rhc (log: $FIXTURE_BUILD_LOG)"
rc=0
(
    cd "$FIXTURE_DIR" &&
    env -u RHC_PACKAGE_PATH -u GHC_PACKAGE_PATH CABAL_DIR="$FIXTURE_CABAL_HOME" \
        "$REBUILT_CABAL" build --offline -O0 -j"$JOBS" exe:rhc-cabal-e2e
) >"$FIXTURE_BUILD_LOG" 2>&1 || rc=$?
if [ "$rc" -ne 0 ]; then
    echo "validate-e2e: FIXTURE BUILD FAILED (exit $rc)" >&2
    tail -80 "$FIXTURE_BUILD_LOG" >&2 || true
    if [ -f "$INVOCATION_LOG" ]; then
        echo "=== rhc invocations ===" >&2
        tail -30 "$INVOCATION_LOG" >&2 || true
    fi
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit "$rc"
fi

FIXTURE_EXE=$(find "$FIXTURE_DIR/dist-newstyle" -type f -name rhc-cabal-e2e -path '*/x/rhc-cabal-e2e/*' -perm -u+x 2>/dev/null | head -n 1 || true)
if [ -z "$FIXTURE_EXE" ] || [ ! -x "$FIXTURE_EXE" ]; then
    echo "validate-e2e: failed to locate built fixture executable under $FIXTURE_DIR/dist-newstyle" >&2
    tail -60 "$FIXTURE_BUILD_LOG" >&2 || true
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
fi

GHC_REF_LOG="$WORKDIR/ghc-ref.log"
if ! mkdir -p "$WORKDIR/ghc-ref-build"; then
    fail_e2e "failed to create ghc reference build directory"
fi
rc=0
(
    cd "$WORKDIR/ghc-ref-build" &&
    "$GHC_PATH" -O0 "$FIXTURE_DIR/app/Main.hs" -o "$WORKDIR/ghc-ref"
) >"$GHC_REF_LOG" 2>&1 || rc=$?
if [ "$rc" -ne 0 ]; then
    echo "validate-e2e: GHC REFERENCE COMPILE FAILED (exit $rc)" >&2
    tail -40 "$GHC_REF_LOG" >&2 || true
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
fi

run_binary() {
    local exe="$1" out="$2" err="$3" rc=0
    timeout 30 "$exe" >"$out" 2>"$err" || rc=$?
    return "$rc"
}
REP_RC=0
run_binary "$WORKDIR/ghc-ref" "$WORKDIR/ghc-ref.out" "$WORKDIR/ghc-ref.err" || REP_RC=$?
if [ "$REP_RC" -ne 0 ]; then
    echo "validate-e2e: GHC reference run failed (exit $REP_RC)" >&2
    cat "$WORKDIR/ghc-ref.err" >&2 || true
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
fi
FIXTURE_RC=0
run_binary "$FIXTURE_EXE" "$WORKDIR/fixture-run.out" "$WORKDIR/fixture-run.err" || FIXTURE_RC=$?
if [ "$FIXTURE_RC" -ne 0 ]; then
    echo "validate-e2e: fixture executable failed (exit $FIXTURE_RC)" >&2
    echo "--- fixture stderr ---" >&2
    cat "$WORKDIR/fixture-run.err" >&2 || true
    echo "--- fixture build log tail ---" >&2
    tail -60 "$FIXTURE_BUILD_LOG" >&2 || true
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
fi
printf 'rhc-cabal-e2e\n' >"$WORKDIR/expected.out"
if ! cmp -s "$WORKDIR/expected.out" "$WORKDIR/ghc-ref.out"; then
    echo "validate-e2e: GHC reference output mismatch" >&2
    echo "expected:" >&2
    cat "$WORKDIR/expected.out" >&2
    echo "actual (GHC):" >&2
    cat "$WORKDIR/ghc-ref.out" >&2
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
fi
if ! cmp -s "$WORKDIR/ghc-ref.out" "$WORKDIR/fixture-run.out"; then
    echo "validate-e2e: fixture output differs from GHC reference" >&2
    echo "GHC:" >&2
    cat "$WORKDIR/ghc-ref.out" >&2
    echo "rhc:" >&2
    cat "$WORKDIR/fixture-run.out" >&2
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
fi

missing_patterns=()
check_invocation() {
    local desc="$1" pattern="$2"
    if ! grep -Eq -- "$pattern" "$INVOCATION_LOG"; then
        missing_patterns+=("$desc (pattern: $pattern)")
    fi
}
check_invocation "numeric-version probe" '(^| )--numeric-version( |$)'
check_invocation "supported-languages probe" '(-package-env=- )?--supported-languages( |$)'
check_invocation "info probe" '(-package-env=- )?--info( |$)'
check_invocation "print-global-package-db probe" '(-package-env=- )?--print-global-package-db( |$)'
check_invocation "print-libdir probe" '(-package-env=- )?--print-libdir( |$)'
check_invocation "pkg dump probe" 'pkg dump( |$).*--global|pkg dump .*--global'
check_invocation "pkg init (createPackageDB)" 'pkg init( |$)'
if ! grep -Eq -- '--make' "$INVOCATION_LOG" ||
    ! grep -E -- '--make' "$INVOCATION_LOG" | grep -Eq -- '(^| )-o( |$)' ||
    ! grep -E -- '--make' "$INVOCATION_LOG" | grep -Fq -- '-this-unit-id' ||
    ! grep -E -- '--make' "$INVOCATION_LOG" | grep -Eq -- '(-package-id base-0\.1\.0|-package base)( |$)'; then
    missing_patterns+=("--make driver invocation with -o, -this-unit-id and base package flag")
fi
if grep -Eq -- 'Setup\.hs' "$INVOCATION_LOG"; then
    missing_patterns+=("unexpected Setup.hs compilation")
fi
if [ "${#missing_patterns[@]}" -gt 0 ]; then
    echo "validate-e2e: wrapper invocation assertions failed:" >&2
    for m in "${missing_patterns[@]}"; do
        echo "  - $m" >&2
    done
    echo "--- rhc invocations ---" >&2
    cat "$INVOCATION_LOG" >&2 || true
    save_failure_logs
    echo "validate-e2e: FAILED" >&2
    exit 1
fi

echo "validate-e2e: fixture output matches GHC reference"
echo "validate-e2e: PASSED (tag Cabal-v3.16.1.0)"
exit 0
