#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if (( $# )); then
    echo 'Usage: bash scripts/kernel_replay.sh' >&2
    exit 2
fi

bash scripts/check.sh
# Limit concurrent module loading for the two native checkers.
for checker in leanchecker leanchecker-paranoid; do
    echo "Running $checker on Nematic"
    LEAN_NUM_THREADS=1 lake env "$checker" Nematic
done
python3 -B scripts/audit.py --scan
echo 'PASS Native replay of Nematic with leanchecker and leanchecker-paranoid.'
