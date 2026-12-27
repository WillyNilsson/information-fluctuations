#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=${LEAN_BIN:-lean}
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build" LEAN_NUM_THREADS=1
version=$("$lean" --version)
echo "$version"
case "$version" in
    "Lean (version 4.36.0,"*) ;;
    *) echo 'Expected Lean 4.36.0.' >&2; exit 1 ;;
esac
for module in Rigidity Contraction Secants Symmetry; do
    echo "Checking $module.lean"
    log="$build/$module.log"
    if ! "$lean" -j1 -o "$build/$module.olean" "$module.lean" > "$log" 2>&1; then
        cat "$log"
        exit 1
    fi
    cat "$log"
    case "$module" in
        Symmetry) count=1 ;;
        *) count=3 ;;
    esac
    test "$(grep -c '^#print axioms ' "$module.lean")" -eq "$count"
    test "$(wc -l < "$log")" -eq "$count"
    test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" -eq "$count"
done
echo 'PASS: four modules compiled and ten axiom reports match Lean core.'
