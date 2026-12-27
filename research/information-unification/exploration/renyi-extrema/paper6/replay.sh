#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
python3 -B chord5/cert.py
python3 -B chord5/near.py
python3 -B z5/patch/boxes.py
python3 -B z5/boxes.py
python3 -B z4/lower.py
python3 -B z4/cert.py
python3 -B test3/tail_check.py
