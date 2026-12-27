#!/bin/sh
# Usage: LEAN_BIN=/absolute/path/to/lean ./verify.sh /absolute/path/to/build-directory
set -eu
cd "$(dirname "$0")"
lean=${LEAN_BIN:-lean}
build=${1:-"$PWD/.build"}
mkdir -p "$build"
export LEAN_PATH="$build" LEAN_NUM_THREADS=1
"$lean" --version
for module in Slope Replay Attainment Equalize Tail; do
    echo "Checking $module.lean"
    if ! "$lean" -j1 -o "$build/$module.olean" "$module.lean" > "$build/$module.log" 2>&1; then
        cat "$build/$module.log"
        exit 1
    fi
    cat "$build/$module.log"
    case "$module" in
      Slope) count=4 ;;
      Attainment) count=2 ;;
      Tail) count=5 ;;
      *) count=1 ;;
    esac
    test "$(grep -c 'depends on axioms:' "$build/$module.log")" -eq "$count"
    test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$build/$module.log")" -eq "$count"
done
echo 'PASS: five modules compiled, thirteen axiom reports match Lean core.'
