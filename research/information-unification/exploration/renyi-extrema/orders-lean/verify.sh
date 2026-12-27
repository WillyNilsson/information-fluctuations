#!/bin/sh
# Usage: LEAN_BIN=/absolute/path/to/lean ./verify.sh [build-directory]
set -eu
cd "$(dirname "$0")"
lean=${LEAN_BIN:-lean}
build=${1:-"$PWD/.build"}
mkdir -p "$build"
export LEAN_PATH="$build" LEAN_NUM_THREADS=1
version=$("$lean" --version)
printf '%s\n' "$version"
case "$version" in
  *"version 4.36.0,"*) ;;
  *) echo "Use Lean 4.36.0" >&2; exit 1 ;;
esac
total=0
for mod in Bounds Branches Pricing Analytic Compact; do
    echo "Checking $mod.lean"
    out="$build/$mod.log"
    if ! "$lean" -j1 -o "$build/$mod.olean" "$mod.lean" >"$out" 2>&1; then
        cat "$out"
        exit 1
    fi
    cat "$out"
    case "$mod" in
      Bounds|Branches) count=3 ;;
      Pricing) count=4 ;;
      Analytic) count=5 ;;
      Compact) count=6 ;;
    esac
    test "$(wc -l < "$out")" -eq "$count"
    test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out")" -eq "$count"
    total=$((total + count))
done
echo "PASS: five Lean modules compiled, $total axiom reports match Lean core."
