#!/bin/sh
# Check the Lean proofs of upper bounds. Run from the repository root after `lake build` (Lean 4.36.0, Mathlib as pinned).
# usage: sh check/check_lean.sh [N-D-W ...]   (default: every entry in upper-bounds/)
# For each entry: read u from upper-bounds.tsv, write Target.lean with the statement CWBounds.UpperBound n d w u,
# compile the proof (solution-one-file.lean if present, else solution.lean) and replay it with check/Judge.lean.
set -u
ROOT=$(pwd)
LEAN_PATH=$(lake env printenv LEAN_PATH) || { echo "run from the repository root, after lake build"; exit 1; }
export LEAN_PATH=".:$LEAN_PATH:$ROOT/.lake/build/lib/lean"
W=$(mktemp -d)
cd "$W"
[ $# -gt 0 ] || set -- $(ls "$ROOT/upper-bounds")
for e in "$@"; do
  u=$(awk -F'\t' -v e="$e" '$1"-"$2"-"$3==e {print $5}' "$ROOT/upper-bounds.tsv")
  f="$ROOT/upper-bounds/$e/solution-one-file.lean"; [ -f "$f" ] || f="$ROOT/upper-bounds/$e/solution.lean"
  if [ -z "$u" ] || [ ! -f "$f" ]; then printf '%s\tNO: entry or proof missing\n' "$e"; continue; fi
  set -- $(echo "$e" | tr '-' ' ')
  rm -f Sol.* Target.*
  printf 'import CWBounds\ntheorem target : CWBounds.UpperBound %s %s %s %s := sorry\n' "$1" "$2" "$3" "$u" > Target.lean
  lean -o Target.olean Target.lean >/dev/null 2>&1
  cp "$f" Sol.lean
  if ! lean -o Sol.olean Sol.lean > sol.log 2>&1; then printf '%s\t%s\tNO: does not compile: %s\n' "$e" "$u" "$(head -c 200 sol.log | tr '\n\t' '  ')"; continue; fi
  printf '%s\t%s\t%s\n' "$e" "$u" "$(lean --run "$ROOT/check/Judge.lean" Sol.olean Target target 2>&1 | tail -1)"
done
rm -rf "$W"
