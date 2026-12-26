#!/bin/bash
# A complete run from a clean checkout, as recorded in reproduce/RECORD.md.
# Usage: bash reproduce/vm_run.sh   (from the root of a fresh checkout; needs internet for Mathlib)
set -u
echo "commit: $(cat COMMIT 2>/dev/null || git rev-parse HEAD)"
echo "date: $(date -u '+%Y-%m-%d %H:%M UTC')"
echo "machine: $(uname -srm), $(nproc) cores"
python3 --version
python3 -m pip install -q -r requirements.txt 2>&1 | tail -3
python3 -m pip list 2>/dev/null | grep -iE "^(mpmath|sympy|python-flint|numpy|scipy) "
echo "=== numerics"
python3 reproduce/run_all.py
echo "run_all exit: $?"
echo "=== Lean"
bash reproduce/lean_build.sh
