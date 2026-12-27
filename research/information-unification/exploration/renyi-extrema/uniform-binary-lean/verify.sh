#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=${LEAN_BIN:-../../../work/dec26-review/lean-scratch/bin/lean}
if [ ! -x "$lean" ]; then lean=${LEAN_BIN:-lean}; fi
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out" LEAN_NUM_THREADS=1
"$lean" --version >"$out/version"
cat "$out/version"
grep -q 'version 4\.36\.0,' "$out/version"
count=0
for mod in Shape Interpolation Powers Laws Posterior Bound Sharp Erasure; do
    log="$out/$mod.log"
    if ! "$lean" -j1 -o "$out/$mod.olean" "$mod.lean" >"$log" 2>&1; then
        cat "$log"
        exit 1
    fi
    cat "$log"
    n=$(grep -c '^#print axioms ' "$mod.lean")
    test "$(wc -l < "$log")" -eq "$n"
    test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" -eq "$n"
    count=$((count+n))
done
test "$count" -eq 32
echo "PASS 8 modules, $count core-only axiom reports"
