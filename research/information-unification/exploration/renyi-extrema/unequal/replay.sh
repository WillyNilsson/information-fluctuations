#!/bin/sh
set -eu
cd "$(dirname "$0")"
workdir=$(mktemp -d)
trap 'rm -f "$workdir/check"; rmdir "$workdir"' EXIT
for source in small pair slack tail; do
    echo "$source.cpp"
    c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math "$source.cpp" \
        $(pkg-config --cflags --libs mpfr gmp) -o "$workdir/check"
    "$workdir/check"
done
python3 -B scale.py
echo 'Additional slack comparison at 69.94731'
for source in slack tail; do
    c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math -DTIGHT_SLACK "$source.cpp" \
        $(pkg-config --cflags --libs mpfr gmp) -o "$workdir/check"
    "$workdir/check"
done
