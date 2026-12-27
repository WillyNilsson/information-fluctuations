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
compile_module() {
    mod=$1
    log="$build/$mod.log"
    if ! "$lean" -j1 -o "$build/$mod.olean" "$mod.lean" >"$log" 2>&1; then
        cat "$log"
        exit 1
    fi
    cat "$log"
    n=$(grep -c '^#print axioms ' "$mod.lean")
    test "$(wc -l < "$log")" -eq "$n"
    test "$(grep -Ec "^'[^']+' depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\]$" "$log")" -eq "$n"
    count=$((count+n))
}
# The original exact profile data and the definition of its gain.
(cd ../dimension-lean && compile_module Profiles)
for mod in Pairing Kernel Wall Move Compress Exact Input Output Channel Rectangular Pattern Group Lift Utility Twice Erased Ratio Basis Dual Cubic NoQuad Signed Owners; do
    compile_module "$mod"
done
test "$count" -eq 93
echo "PASS 23 sparse support, rectangular transfer, capacity comparison and duality modules, $count core axiom reports, plus Profiles."
