#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=${LEAN_BIN:-lean}
build="$(mktemp -d)"
export LEAN_PATH="$build" LEAN_NUM_THREADS=1
"$lean" --version
log="$build/Potts.log"
if ! "$lean" -j1 -o "$build/Potts.olean" Potts.lean > "$log" 2>&1; then
    cat "$log"
    exit 1
fi
cat "$log"
count=$(grep -c '^#print axioms ' Potts.lean)
test "$count" -eq 3
test "$(wc -l < "$log")" -eq "$count"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" -eq "$count"
echo "PASS: Potts.lean compiled and $count axiom reports match Lean core."
