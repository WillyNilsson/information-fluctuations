#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh replay-cutoff.sh
sh unequal/replay.sh
sh pressure-lean/verify.sh
sh count-lean/verify.sh
echo 'PASS: cumulative numerical and Lean replay through the unequal-scale review.'
