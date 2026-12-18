#!/usr/bin/env bash
# Validate the companion Cabal RHC flavour patches by applying them to
# pristine Cabal tag sources and compiling the patched Cabal-syntax + Cabal
# libraries with cabal-install (GHC 9.12.2 / cabal 3.16.1.0 recommended).
#
# Usage: contrib/cabal/validate-patches.sh [3.14|3.16|all] [--keep-work] [--no-network] [--version]
#
# Environment: JOBS (default: nproc), HYPHA_SOURCE_DIR (default:
# ~/.cache/hypha/source), CABAL (default: cabal), GHC (default: ghc).
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
PATCH_DIR="$SCRIPT_DIR"
HYPHA_SOURCE_DIR="${HYPHA_SOURCE_DIR:-$HOME/.cache/hypha/source}"
CABAL="${CABAL:-cabal}"
GHC="${GHC:-ghc}"
JOBS="${JOBS:-$(nproc 2>/dev/null || echo 4)}"

version=all
keep_work=0
no_network=0

usage() {
    sed -n '2,9p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'
}

for arg in "$@"; do
    case "$arg" in
        3.14|3.16|all) version="$arg" ;;
        --keep-work) keep_work=1 ;;
        --no-network) no_network=1 ;;
        --version) echo "validate-patches 1.0"; exit 0 ;;
        -h|--help) usage; exit 0 ;;
        *) echo "validate-patches: unknown argument: $arg" >&2; usage >&2; exit 2 ;;
    esac
done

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
    echo "validate-patches: '$CABAL' not found; put GHC/cabal on PATH (e.g. export PATH=\"\$HOME/.ghcup/bin:\$PATH\")" >&2
    exit 2
fi
if ! GHC_PATH=$(resolve_executable "$GHC"); then
    echo "validate-patches: '$GHC' not found; put GHC/cabal on PATH (e.g. export PATH=\"\$HOME/.ghcup/bin:\$PATH\")" >&2
    exit 2
fi
if ! command -v patch >/dev/null 2>&1; then
    echo "validate-patches: 'patch' not found" >&2
    exit 2
fi

if ! GHC_VERSION=$("$GHC_PATH" --version); then
    echo "validate-patches: failed to run '$GHC' --version" >&2
    exit 2
fi
if ! CABAL_VERSION=$("$CABAL_PATH" --version | sed -n '1p'); then
    echo "validate-patches: failed to run '$CABAL' --version" >&2
    exit 2
fi

echo "validate-patches: $GHC_VERSION"
echo "validate-patches: $CABAL_VERSION"
echo "validate-patches: jobs=$JOBS"

WORKDIR=$(mktemp -d "${TMPDIR:-/tmp}/cabal-rhc-validate.XXXXXX")
cleanup() {
    if [ "$keep_work" -eq 1 ]; then
        echo "validate-patches: kept workdir $WORKDIR"
    else
        rm -rf "$WORKDIR" || true
    fi
}
trap cleanup EXIT

version_tag() {
    case "$1" in
        3.14) echo "Cabal-v3.14.1.0" ;;
        3.16) echo "Cabal-v3.16.1.0" ;;
    esac
}

# Populate $2 with a pristine git-layout Cabal tag tree for version $1.
# Prefer the GitHub tag tarball (exact git layout); fall back to the cached
# hypha sdists laid out as Cabal/ + Cabal-syntax/. The cache is only read.
materialize_tree() {
    local ver="$1" dest="$2" tag tarball cabal_sdist syntax_sdist
    tag=$(version_tag "$ver") || return 1
    tarball="$WORKDIR/$tag.tar.gz"

    if ! mkdir -p "$dest"; then
        echo "validate-patches [$ver]: failed to create $dest" >&2
        return 1
    fi

    if [ "$no_network" -eq 0 ]; then
        echo "validate-patches [$ver]: fetching $tag tarball"
        if curl -fsSL --retry 2 --max-time 120 \
            "https://github.com/haskell/cabal/archive/refs/tags/$tag.tar.gz" \
            -o "$tarball"; then
            if ! tar -xzf "$tarball" -C "$dest" --strip-components=1; then
                echo "validate-patches [$ver]: failed to extract $tarball" >&2
                rm -f "$tarball" || true
                return 1
            fi
            rm -f "$tarball" || true
            return 0
        fi
        rm -f "$tarball" || true
        echo "validate-patches [$ver]: download failed; falling back to hypha cache" >&2
    fi

    cabal_sdist="$HYPHA_SOURCE_DIR/Cabal-${tag#Cabal-v}"
    syntax_sdist="$HYPHA_SOURCE_DIR/Cabal-syntax-${tag#Cabal-v}"
    if [ -d "$cabal_sdist" ] && [ -d "$syntax_sdist" ]; then
        echo "validate-patches [$ver]: using cached hypha sources ($HYPHA_SOURCE_DIR)"
        if ! cp -R "$cabal_sdist" "$dest/Cabal"; then
            echo "validate-patches [$ver]: failed to copy $cabal_sdist" >&2
            return 1
        fi
        if ! cp -R "$syntax_sdist" "$dest/Cabal-syntax"; then
            echo "validate-patches [$ver]: failed to copy $syntax_sdist" >&2
            return 1
        fi
        return 0
    fi

    echo "validate-patches [$ver]: no source available (network disabled and cache missing: $cabal_sdist, $syntax_sdist)" >&2
    return 1
}

# Paths touched by either patch (for warning attribution).
patched_modules_re='Distribution/Simple/(RHC|Register)\.hs|Distribution/Compiler\.hs|Distribution/Simple/Setup/Config\.hs|Distribution/Simple/(Configure|Compiler|Build|Program|Program/Builtin|Program/GHC|GHC/ImplInfo|GHC/Internal)\.hs'

validate_one() {
    local ver="$1" tag tree patchfile log dryrun_log apply_log rc warnings patched_warnings
    tag=$(version_tag "$ver") || return 1
    tree="$WORKDIR/$ver"
    patchfile="$PATCH_DIR/rhc-flavour-$ver.patch"
    log="$WORKDIR/build-$ver.log"
    dryrun_log="$WORKDIR/dryrun-$ver.log"
    apply_log="$WORKDIR/apply-$ver.log"

    if [ ! -f "$patchfile" ]; then
        echo "validate-patches [$ver]: missing patch $patchfile" >&2
        return 1
    fi
    materialize_tree "$ver" "$tree" || return 1

    echo "validate-patches [$ver]: dry-run patch"
    if ! patch --dry-run -p1 -d "$tree" < "$patchfile" >"$dryrun_log" 2>&1; then
        echo "validate-patches [$ver]: PATCH DRY-RUN FAILED ($patchfile)" >&2
        cat "$dryrun_log" >&2 || true
        return 1
    fi

    echo "validate-patches [$ver]: apply patch"
    if ! patch -p1 -d "$tree" < "$patchfile" >"$apply_log" 2>&1; then
        echo "validate-patches [$ver]: PATCH APPLY FAILED ($patchfile)" >&2
        cat "$apply_log" >&2 || true
        return 1
    fi

    if ! printf '%s\n' \
        'packages: Cabal-syntax Cabal' \
        'active-repositories: none' \
        'tests: False' \
        'benchmarks: False' >"$tree/cabal.project"; then
        echo "validate-patches [$ver]: failed to write $tree/cabal.project" >&2
        return 1
    fi

    echo "validate-patches [$ver]: building patched Cabal-syntax + Cabal (log: $log)"
    rc=0
    (cd "$tree" && "$CABAL_PATH" build --offline --with-compiler="$GHC_PATH" -O0 -j"$JOBS" all) >"$log" 2>&1 || rc=$?

    warnings=$(grep -cE '(^|[^[:alnum:]_])[Ww]arning:' "$log" 2>/dev/null || true)
    patched_warnings=$(grep -E '(^|[^[:alnum:]_])[Ww]arning:' "$log" 2>/dev/null | grep -E "$patched_modules_re" || true)
    echo "validate-patches [$ver]: warnings total=$warnings"
    if [ -n "$patched_warnings" ]; then
        echo "validate-patches [$ver]: warnings in patched modules:"
        printf '%s\n' "$patched_warnings"
    else
        echo "validate-patches [$ver]: no warnings in patched modules"
    fi

    if [ "$rc" -ne 0 ]; then
        echo "validate-patches [$ver]: BUILD FAILED (exit $rc)" >&2
        if [ -f "$log" ]; then
            tail -60 "$log" >&2 || true
        fi
        if [ "$keep_work" -eq 0 ]; then
            local saved="${TMPDIR:-/tmp}/cabal-rhc-validate-$ver.log"
            if cp "$log" "$saved"; then
                echo "validate-patches [$ver]: full log saved to $saved" >&2
            else
                echo "validate-patches [$ver]: failed to save full log to $saved" >&2
            fi
        fi
        return "$rc"
    fi

    echo "validate-patches [$ver]: OK (tag $tag)"
    return 0
}

status=0
case "$version" in
    3.14) validate_one 3.14 || status=$? ;;
    3.16) validate_one 3.16 || status=$? ;;
    all)
        validate_one 3.14 || status=$?
        if [ "$status" -eq 0 ]; then
            validate_one 3.16 || status=$?
        fi
        ;;
esac

if [ "$status" -ne 0 ]; then
    echo "validate-patches: FAILED" >&2
else
    echo "validate-patches: PASSED ($version)"
fi
exit "$status"
