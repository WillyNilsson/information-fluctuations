#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cmp corrected-constants.py ../extreme/constants.py
python3 -B margins.py
python3 -B single.py
python3 -B deletion.py
for name in charge local extra; do
    echo "$name"
    c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math "$name.cpp" $(pkg-config --cflags --libs mpfr gmp) -o "$build/test"
    "$build/test"
done
cd ..
for file in low/range.md low-slack-review.md; do
    sed -n '/^~~~python$/,/^~~~$/p' "$file" | sed '1d;$d' > "$build/check.py"
    test -s "$build/check.py"
    python3 -B "$build/check.py"
done
(cd stability-lean && shasum -a 256 -c SHA256SUMS && sh verify.sh)
echo 'PASS: endpoint comparisons and stability-lean.'
