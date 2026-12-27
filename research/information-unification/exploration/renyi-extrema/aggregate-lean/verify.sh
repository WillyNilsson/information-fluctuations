#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=${LEAN_BIN:-lean}
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build" LEAN_NUM_THREADS=1
"$lean" --version | tee "$build/version"
grep -q 'version 4\.36\.0,' "$build/version"
count=0
for mod in Count Pair Weights Scalar Finite Model Average Charge Normalize Price Retained; do
    log="$build/$mod.log"
    if ! "$lean" -j1 -o "$build/$mod.olean" "$mod.lean" >"$log" 2>&1; then
        cat "$log"
        exit 1
    fi
    cat "$log"
    n=$(grep -c '^#print axioms ' "$mod.lean")
    test "$(wc -l < "$log")" -eq "$n"
    test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" -eq "$n"
    count=$((count+n))
done
test "$count" -eq 58
echo "PASS: Count, Pair, Weights, Scalar, Finite, Model, Average, Charge, Normalize, Price, Retained compiled and $count axiom reports match Lean core."
