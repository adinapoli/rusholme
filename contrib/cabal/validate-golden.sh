#!/usr/bin/env bash
# Run the compiled Cabal RHC golden driver against patched Cabal 3.16.1.0
# and a logging rhc wrapper (GHC 9.12.2 / cabal 3.16.1.0 recommended).
#
# Usage: contrib/cabal/validate-golden.sh [3.16] [--no-network] [--keep-work] [--rhc PATH] [--version]
#
# Environment: JOBS (default: nproc), HYPHA_SOURCE_DIR (default:
# ~/.cache/hypha/source), CABAL (default: cabal), GHC (default: ghc),
# RHC (default: <repo>/zig-out/bin/rhc).
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
REPO_ROOT=$(cd "$SCRIPT_DIR/../.." && pwd)
PATCH_FILE="$SCRIPT_DIR/rhc-flavour-3.16.patch"
GOLDEN_SRC_DIR="$SCRIPT_DIR/golden"
HYPHA_SOURCE_DIR="${HYPHA_SOURCE_DIR:-$HOME/.cache/hypha/source}"
CABAL="${CABAL:-cabal}"
GHC="${GHC:-ghc}"
JOBS="${JOBS:-$(nproc 2>/dev/null || echo 4)}"
RHC="${RHC:-$REPO_ROOT/zig-out/bin/rhc}"

version=3.16
keep_work=0
no_network=0
rhc_arg=""
rhc_set=0

usage() {
    sed -n '2,9p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'
}

while [ "$#" -gt 0 ]; do
    arg="$1"
    case "$arg" in
        3.16)
            version="$arg"
            shift
            ;;
        3.14)
            echo "validate-golden: unsupported Cabal version '$arg'; the golden driver targets 3.16.1.0 only" >&2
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
                echo "validate-golden: --rhc requires a path argument" >&2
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
            echo "validate-golden 1.0"
            exit 0
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            echo "validate-golden: unknown argument: $arg" >&2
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
    echo "validate-golden: '$CABAL' not found; put GHC/cabal on PATH (e.g. export PATH=\"\$HOME/.ghcup/bin:\$PATH\")" >&2
    exit 2
fi
if ! GHC_PATH=$(resolve_executable "$GHC"); then
    echo "validate-golden: '$GHC' not found; put GHC/cabal on PATH (e.g. export PATH=\"\$HOME/.ghcup/bin:\$PATH\")" >&2
    exit 2
fi
if ! RHC_PATH=$(resolve_executable "$RHC"); then
    echo "validate-golden: '$RHC' not found or not executable; run 'zig build' to build zig-out/bin/rhc or pass --rhc PATH" >&2
    exit 2
fi
if ! command -v patch >/dev/null 2>&1; then
    echo "validate-golden: 'patch' not found" >&2
    exit 2
fi

if ! GHC_VERSION=$("$GHC_PATH" --version); then
    echo "validate-golden: failed to run '$GHC' --version" >&2
    exit 2
fi
if ! CABAL_VERSION=$("$CABAL_PATH" --version | sed -n '1p'); then
    echo "validate-golden: failed to run '$CABAL' --version" >&2
    exit 2
fi

if ! RHC_GLOBAL_DB=$("$RHC_PATH" --print-global-package-db 2>/dev/null); then
    echo "validate-golden: '$RHC_PATH --print-global-package-db' failed" >&2
    exit 2
fi
if [ -z "$RHC_GLOBAL_DB" ] || [ ! -d "$RHC_GLOBAL_DB" ]; then
    echo "validate-golden: rhc global package database '$RHC_GLOBAL_DB' does not exist; run 'zig build' to populate zig-out/lib/rhc-store" >&2
    exit 2
fi

if [ ! -f "$PATCH_FILE" ]; then
    echo "validate-golden: missing patch $PATCH_FILE" >&2
    echo "validate-golden: FAILED" >&2
    exit 1
fi
if [ ! -s "$PATCH_FILE" ]; then
    echo "validate-golden: patch $PATCH_FILE is empty" >&2
    echo "validate-golden: FAILED" >&2
    exit 1
fi
if [ ! -f "$GOLDEN_SRC_DIR/rhc-cabal-golden.cabal" ] || [ ! -f "$GOLDEN_SRC_DIR/Main.hs" ]; then
    echo "validate-golden: golden package missing in $GOLDEN_SRC_DIR" >&2
    echo "validate-golden: FAILED" >&2
    exit 1
fi

echo "validate-golden: $GHC_VERSION"
echo "validate-golden: $CABAL_VERSION"
echo "validate-golden: rhc=$RHC_PATH"
echo "validate-golden: jobs=$JOBS"

WORKDIR=$(mktemp -d "${TMPDIR:-/tmp}/cabal-rhc-validate-golden.XXXXXX")
WORKDIR=$(cd "$WORKDIR" && pwd -P)
cleanup() {
    if [ "$keep_work" -eq 1 ]; then
        echo "validate-golden: kept workdir $WORKDIR"
    else
        rm -rf "$WORKDIR" || true
    fi
}
trap cleanup EXIT

case "$WORKDIR" in
    *[[:space:]]*)
        echo "validate-golden: workdir path must not contain whitespace: $WORKDIR" >&2
        exit 2
        ;;
esac

save_failure_logs() {
    local saved="${TMPDIR:-/tmp}/cabal-rhc-validate-golden.log" f
    {
        for f in dryrun.log apply.log validate-build.log validate-golden-driver.log rhc-invocations.log; do
            if [ -f "$WORKDIR/$f" ]; then
                echo "=== $f ==="
                cat "$WORKDIR/$f"
            fi
        done
    } >"$saved" 2>/dev/null || true
    if [ -f "$saved" ]; then
        echo "validate-golden: full logs saved to $saved" >&2
    fi
}

fail_golden() {
    echo "validate-golden: $*" >&2
    echo "validate-golden: FAILED" >&2
    exit 1
}

# Populate $WORKDIR with a pristine git-layout Cabal-v3.16.1.0 tree.
# Prefer the GitHub tag tarball (exact git layout); fall back to the cached
# hypha sdists laid out as Cabal/ + Cabal-syntax/. The cache is only read.
materialize_tree() {
    local tag="Cabal-v3.16.1.0"
    local tarball="$WORKDIR/$tag.tar.gz"
    local dest="$WORKDIR" cabal_sdist syntax_sdist
    if [ "$no_network" -eq 0 ]; then
        echo "validate-golden: fetching $tag tarball"
        if curl -fsSL --retry 2 --max-time 120 \
            "https://github.com/haskell/cabal/archive/refs/tags/$tag.tar.gz" \
            -o "$tarball"; then
            if ! tar -xzf "$tarball" -C "$dest" --strip-components=1; then
                echo "validate-golden: failed to extract $tarball" >&2
                rm -f "$tarball" || true
                return 1
            fi
            rm -f "$tarball" || true
            return 0
        fi
        rm -f "$tarball" || true
        echo "validate-golden: download failed; falling back to hypha cache" >&2
    fi

    cabal_sdist="$HYPHA_SOURCE_DIR/Cabal-${tag#Cabal-v}"
    syntax_sdist="$HYPHA_SOURCE_DIR/Cabal-syntax-${tag#Cabal-v}"
    if [ -d "$cabal_sdist" ] && [ -d "$syntax_sdist" ]; then
        echo "validate-golden: using cached hypha sources ($HYPHA_SOURCE_DIR)"
        if ! cp -R "$cabal_sdist" "$dest/Cabal"; then
            echo "validate-golden: failed to copy $cabal_sdist" >&2
            return 1
        fi
        if ! cp -R "$syntax_sdist" "$dest/Cabal-syntax"; then
            echo "validate-golden: failed to copy $syntax_sdist" >&2
            return 1
        fi
        return 0
    fi

    echo "validate-golden: no source available (network disabled and cache missing: $cabal_sdist, $syntax_sdist)" >&2
    return 1
}

# Paths touched by the patch (for warning attribution).
patched_modules_re='Distribution/Simple/(RHC|Register)\.hs|Distribution/Compiler\.hs|Distribution/Simple/Setup/Config\.hs|Distribution/Simple/(Configure|Compiler|Build|Program|Program/Builtin|Program/GHC|GHC/ImplInfo|GHC/Internal)\.hs'

if ! materialize_tree; then
    echo "validate-golden: FAILED" >&2
    exit 1
fi

echo "validate-golden: dry-run patch"
if ! patch --dry-run -p1 -d "$WORKDIR" <"$PATCH_FILE" >"$WORKDIR/dryrun.log" 2>&1; then
    echo "validate-golden: PATCH DRY-RUN FAILED ($PATCH_FILE)" >&2
    cat "$WORKDIR/dryrun.log" >&2 || true
    save_failure_logs
    echo "validate-golden: FAILED" >&2
    exit 1
fi

echo "validate-golden: apply patch"
if ! patch -p1 -d "$WORKDIR" <"$PATCH_FILE" >"$WORKDIR/apply.log" 2>&1; then
    echo "validate-golden: PATCH APPLY FAILED ($PATCH_FILE)" >&2
    cat "$WORKDIR/apply.log" >&2 || true
    save_failure_logs
    echo "validate-golden: FAILED" >&2
    exit 1
fi

if ! cp -R "$GOLDEN_SRC_DIR" "$WORKDIR/rhc-golden"; then
    fail_golden "failed to copy golden package into $WORKDIR/rhc-golden"
fi

if ! printf '%s\n' \
    'packages: Cabal-syntax Cabal rhc-golden' \
    'active-repositories: none' \
    'tests: False' \
    'benchmarks: False' >"$WORKDIR/cabal.project"; then
    fail_golden "failed to write $WORKDIR/cabal.project"
fi

BUILD_LOG="$WORKDIR/validate-build.log"
echo "validate-golden: building patched Cabal-syntax + Cabal + golden package (log: $BUILD_LOG)"
rc=0
(cd "$WORKDIR" && "$CABAL_PATH" build --offline --with-compiler="$GHC_PATH" -O0 -j"$JOBS" all) >"$BUILD_LOG" 2>&1 || rc=$?

warnings=$(grep -cE '(^|[^[:alnum:]_])[Ww]arning:' "$BUILD_LOG" 2>/dev/null || true)
warnings=${warnings:-0}
patched_warnings=$(grep -E '(^|[^[:alnum:]_])[Ww]arning:' "$BUILD_LOG" 2>/dev/null | grep -E "$patched_modules_re" || true)
golden_warnings=$(grep -E '(^|[^[:alnum:]_])[Ww]arning:' "$BUILD_LOG" 2>/dev/null | grep -E 'rhc-golden|Main\.hs' || true)
echo "validate-golden: warnings total=$warnings"
if [ -n "$patched_warnings" ]; then
    echo "validate-golden: warnings in patched modules:"
    printf '%s\n' "$patched_warnings"
else
    echo "validate-golden: no warnings in patched modules"
fi
if [ -n "$golden_warnings" ]; then
    echo "validate-golden: warnings in golden package:"
    printf '%s\n' "$golden_warnings"
else
    echo "validate-golden: no warnings in golden package"
fi

if [ "$rc" -ne 0 ]; then
    echo "validate-golden: BUILD FAILED (exit $rc)" >&2
    tail -80 "$BUILD_LOG" >&2 || true
    save_failure_logs
    echo "validate-golden: FAILED" >&2
    exit "$rc"
fi

GOLDEN_BIN=""
if GOLDEN_BIN=$(cd "$WORKDIR" && "$CABAL_PATH" list-bin -O0 --with-compiler="$GHC_PATH" rhc-cabal-golden:exe:golden 2>>"$BUILD_LOG"); then
    GOLDEN_BIN=$(printf '%s\n' "$GOLDEN_BIN" | tail -n 1)
else
    GOLDEN_BIN=""
fi
if [ -z "$GOLDEN_BIN" ] || [ ! -x "$GOLDEN_BIN" ]; then
    GOLDEN_BIN=$(find "$WORKDIR/dist-newstyle" -type f -name golden -path '*/x/golden/*' -perm -u+x 2>/dev/null | head -n 1 || true)
fi
if [ -z "$GOLDEN_BIN" ] || [ ! -x "$GOLDEN_BIN" ]; then
    echo "validate-golden: failed to locate golden executable" >&2
    tail -60 "$BUILD_LOG" >&2 || true
    save_failure_logs
    echo "validate-golden: FAILED" >&2
    exit 1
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

GOLDEN_LOG="$WORKDIR/validate-golden-driver.log"
echo "validate-golden: running golden driver"
rc=0
( env -u RHC_PACKAGE_PATH -u GHC_PACKAGE_PATH "$GOLDEN_BIN" "$WRAPPER" "$INVOCATION_LOG" ) >"$GOLDEN_LOG" 2>&1 || rc=$?
cat "$GOLDEN_LOG" || true

if [ "$rc" -ne 0 ]; then
    echo "validate-golden: GOLDEN DRIVER FAILED (exit $rc)" >&2
    save_failure_logs
    echo "validate-golden: FAILED" >&2
    exit "$rc"
fi
if ! grep -qF 'rhc-cabal-golden: PASS' "$GOLDEN_LOG"; then
    echo "validate-golden: golden driver exited 0 but did not print PASS marker" >&2
    save_failure_logs
    echo "validate-golden: FAILED" >&2
    exit 1
fi

echo "validate-golden: PASSED (tag Cabal-v3.16.1.0)"
exit 0
