#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=${LEAN_BIN:-lean}
build="$(mktemp -d)"
export LEAN_PATH="$build" LEAN_NUM_THREADS=1
"$lean" --version
log="$build/Stationarity.log"
if ! "$lean" -j1 -o "$build/Stationarity.olean" Stationarity.lean > "$log" 2>&1; then
    cat "$log"
    exit 1
fi
cat "$log"
test "$(wc -l < "$log")" -eq 2
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" -eq 2
echo 'PASS: Stationarity.lean compiled and both axiom reports match Lean core.'
