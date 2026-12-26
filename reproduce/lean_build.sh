#!/bin/bash
# The Lean part of the record: a complete `lake build` from a clean checkout.
# Usage: bash reproduce/lean_build.sh   (from the root of a fresh checkout; needs internet for Lean and Mathlib's cache)
set -u
OUT=${1:-reproduce/output}
mkdir -p "$OUT"
echo "commit: $(git rev-parse HEAD)"
echo "working tree clean: $([ -z "$(git status --porcelain)" ] && echo yes || echo no)"
echo "date: $(date -u '+%Y-%m-%d %H:%M UTC')"
echo "machine: $(uname -srm), $(nproc) cores"
export ELAN_HOME="${ELAN_HOME:-$PWD/.lake/elan-home}"
if [ ! -x "$ELAN_HOME/bin/lake" ]; then
  mkdir -p .lake
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --no-modify-path --default-toolchain none > /dev/null 2>&1
fi
export PATH="$ELAN_HOME/bin:$PATH"
lake --version
lean --version
lake exe cache get > "$OUT/lean_cache.txt" 2>&1; echo "cache get exit: $?"
lake build > "$OUT/lean_build.txt" 2>&1; echo "lake build exit: $?"
echo "errors or sorry in the build log: $(grep -ciE '(^|[^a-z])error|declaration uses .sorry.' "$OUT/lean_build.txt")"
echo "theorems whose axioms were printed: $(grep -c 'depends on axioms' "$OUT/lean_build.txt")"
echo "of these with axioms beyond propext, Classical.choice, Quot.sound: $(grep 'depends on axioms' "$OUT/lean_build.txt" | grep -vcE '\[(propext|Classical.choice|Quot.sound|, )*\]')"
echo "axiom, sorry, admit or native_decide in the sources: $(grep -rnE '^\s*axiom |\bsorry\b|\badmit\b|native_decide' --include=*.lean DiscreteSmoothing SmoothingCore PaperA PaperB | grep -vE 'zero `?(sorry|sorryAx)|`sorry`|sorryAx|/ `native_decide`' | wc -l)"
