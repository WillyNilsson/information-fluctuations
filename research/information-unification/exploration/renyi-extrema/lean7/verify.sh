#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=${LEAN_BIN:-lean}
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build" LEAN_NUM_THREADS=1
"$lean" --version | tee "$build/version"
grep -q 'version 4\.36\.0,' "$build/version"
for mod in Prior Residual; do
    src="$mod.lean"
    if test "$mod" = Prior; then src="../lean6/Prior.lean"; fi
    log="$build/$mod.log"
    if ! "$lean" -j1 -R "$(dirname "$src")" -o "$build/$mod.olean" "$src" >"$log" 2>&1; then
        cat "$log"
        exit 1
    fi
    cat "$log"
    n=$(grep -c '^#print axioms ' "$src")
    test "$(wc -l < "$log")" -eq "$n"
    test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" -eq "$n"
done
