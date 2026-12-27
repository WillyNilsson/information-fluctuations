#!/bin/sh
# Run in a clean extracted packet. All scripts work offline.
set -eu
cd "$(dirname "$0")"
python3 --version
python3 -B check-renyi.py
(
 cd optimum
 python3 -B check.py
 python3 -B root.py
 python3 -B alternate/compact.py
 python3 -B channels.py
)
python3 -B generalization/verify.py
python3 -B generalization/examples.py
sh higher/replay.sh
python3 -B higher/channels45.py
for package in optimum-lean orders-lean dimension-lean higher-lean; do
    echo "$package"
    sh "$package/verify.sh" "$(mktemp -d)"
done
printf 'PASS: all numerical programs and all Lean packages completed.\n'
