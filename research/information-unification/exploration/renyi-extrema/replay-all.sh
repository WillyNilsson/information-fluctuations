#!/bin/sh
# Run these sequentially from the extracted proof folder.
set -eu
cd "$(dirname "$0")"
sh replay-uniform.sh
sh replay-cone.sh
sh replay-frontiers.sh
sh replay-continuum.sh
echo "PASS all four proof suites"
