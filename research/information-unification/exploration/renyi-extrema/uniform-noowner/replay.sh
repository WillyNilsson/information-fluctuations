#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh repeat.sh
sh pairs.sh
sh count.sh
