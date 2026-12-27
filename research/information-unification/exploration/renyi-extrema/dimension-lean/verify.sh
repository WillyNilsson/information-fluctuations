#!/bin/sh
# Usage: LEAN_BIN=/absolute/path/to/lean ./verify.sh /absolute/path/to/build-directory
set -eu
cd "$(dirname "$0")"
lean=${LEAN_BIN:-lean}
build=${1:-"$(mktemp -d)"}
mkdir -p "$build"
export LEAN_PATH="$build" LEAN_NUM_THREADS=1
"$lean" --version
for module in Profiles Extension Scalar Increase Renyi; do
    echo "Checking $module.lean"
    log="$build/$module.log"
    if ! "$lean" -j1 -o "$build/$module.olean" "$module.lean" > "$log" 2>&1; then
        cat "$log"
        exit 1
    fi
    cat "$log"
    case "$module" in
      Profiles|Scalar) count=3 ;;
      Increase) count=8 ;;
      Extension|Renyi) count=4 ;;
    esac
    test "$(grep -c '^#print axioms ' "$module.lean")" -eq "$count"
    test "$(wc -l < "$log")" -eq "$count"
    test "$(grep -Ec "^(.* depends on axioms: \[propext(, Classical[.]choice, Quot[.]sound)?\]|.* does not depend on any axioms)$" "$log")" -eq "$count"
done
echo 'PASS: five modules compiled, 22 axiom reports match Lean core or use no axioms.'
