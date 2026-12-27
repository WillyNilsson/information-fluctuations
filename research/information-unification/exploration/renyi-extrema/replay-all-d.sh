#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh replay-renyi.sh
python3 -B all-d/crossover.py
python3 -B all-d/channel.py
for package in saturation-lean potts-lean; do
    echo "$package"
    sh "$package/verify.sh"
done
echo 'PASS: full numerical and Lean replay completed.'
