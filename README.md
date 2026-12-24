# New codes and upper bounds for A(n,d,w)

```
New codes and upper bounds for A(n,d,w), 24 December 2026

A(n,d,w) is the maximum size of a binary code with word length n, minimum distance d, and constant weight w.
These codes and bounds came out of an experiment run by Eli Krenzke, in which AI agents worked on the table on
23 and 24 December 2026, one alone and up to 36 together. All of them were checked independently afterwards.

new-codes.tsv    164 new codes, i.e. improved lower bounds: n, d, w, the lower bound on your page (23 Dec 2026), the new
                 lower bound, the best upper bound now, and the file.
                 new-codes/N-D-W/code.txt has one code word per line, as a 0/1 string of length n.
                 how.md is the agents' description of the construction.
upper-bounds.tsv 254 new upper bounds: n, d, w, the upper bound on your page, the new upper bound, the best lower bound
                 now, and the proof. For entries where the page shows only a lower bound, the column gives the value
                 that the Johnson bound (both parts) yields from the other bounds, and the new bound is below it.
                 Nine entries now have lower bound = upper bound (marked "optimum"). For A(44,12,7) = 38 and
                 A(72,14,8) = 89 the lower bound is the one on your page; we rebuilt both codes and checked them.

To check everything yourself, see "Checking" at the end.

Proofs of upper bounds are in Lean 4 with Mathlib. Each proves `CWBounds.UpperBound n d w u` from CWBounds.lean:
every set of binary words of length n and weight w, with pairwise distance at least d, has at most u words.
Where a proof uses helper modules, solution-one-file.lean is the same proof with them joined in; the helpers are
also in lean-helpers/. how.md is the argument in words.

Checks, done outside the agents' environment:
- codes: each word has weight w, all words are distinct, all distances are >= d; the program that produced each
  code was rerun from scratch without network access and gave the same words.
- upper bounds: each Lean proof was compiled in a clean container and checked by the kernel against a separately
  built copy of the statement; only the axioms propext, Classical.choice and Quot.sound are allowed (no
  native_decide, no sorry). Many proofs end in a finite search done with `decide +kernel`. For A(23,8,6),
  A(33,10,6) and A(42,12,7) the final searches were also rewritten independently, with the same result.
- no new upper bound is below a known lower bound.

Already published: A(59,14,8) <= 58 is in R. Tripodo, hexagonmath.org 2611.00901 (November 2026); only the step
from 58 to 57 is new here. We found the other bounds nowhere in print, but could not read every paper on packings
with block size 5 to 7.

Checking (from this folder):
- codes:  python3 check/check_codes.py
  checks every code in new-codes.tsv: length, weight, distinct words, distance, size.
- proofs: install Lean (elan picks 4.36.0 from lean-toolchain), then
            lake exe cache get && lake build
            sh check/check_lean.sh            (or name entries: sh check/check_lean.sh 44-12-7 72-14-8)
  For each entry, check_lean.sh writes the statement CWBounds.UpperBound n d w u with u from upper-bounds.tsv,
  compiles the proof, and check/Judge.lean replays every constant of it in the kernel, checks that its theorem
  `solution` has exactly that statement, and allows only the axioms propext, Classical.choice and Quot.sound.
  Some proofs take several minutes each.
```
