#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=${LEAN_BIN:-lean}
build="$(mktemp -d)"
export LEAN_PATH="$build" LEAN_NUM_THREADS=1
"$lean" --version
for module in Sums Grid Tilt Average Endpoints Certificate; do
    echo "Checking $module.lean"
    log="$build/$module.log"
    if ! "$lean" -j1 -o "$build/$module.olean" "$module.lean" > "$log" 2>&1; then
        cat "$log"
        exit 1
    fi
    cat "$log"
    case "$module" in
      Sums) test ! -s "$log"; continue ;;
      Endpoints) count=2 ;;
      *) count=3 ;;
    esac
    test "$(grep -c '^#print axioms ' "$module.lean")" -eq "$count"
    test "$(wc -l < "$log")" -eq "$count"
    test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" -eq "$count"
done
echo 'PASS: six modules compiled and fourteen axiom reports match Lean core.'
