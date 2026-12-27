#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

if (( $# > 1 )); then
    echo 'Usage: bash scripts/check.sh [--scan|--test|--markdown]' >&2
    exit 2
fi
case "${1-}" in
    --scan|--test|-h|--help) exec python3 -B scripts/audit.py "$@" ;;
    --markdown|'') ;;
    *) echo "Unknown option $1" >&2; exit 2 ;;
esac

# Keep stdout available for the report in --markdown mode.
python3 -B scripts/audit.py --scan >&2
pkg=.lake/packages/mathlib
if [[ ! -f "$pkg/.lake/build/lib/lean/Mathlib.olean" ]]; then
    if [[ -L .lake || -L .lake/packages || -L "$pkg" ]]; then
        echo 'Missing Mathlib.olean in a linked dependency tree. Check the cache.' >&2
        exit 1
    fi
    lake exe cache get >&2
fi
lake --no-cache build Nematic RegistrySolution >&2
python3 -B scripts/audit.py "$@"
if (( $# == 0 )); then
    echo 'PASS Build, source checks and mapped axiom reports.'
fi
