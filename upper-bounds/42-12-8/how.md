# A(42,12,8) ≤ 147

Johnson step from `../41-12-7` (see its proof and discussion). Restricting
to blocks through one point and deleting that point leaves a (41,12,7)
code, so counting incidences gives 8M ≤ 42·28. The Lean solution imports
that bound and uses the Johnson lemma from `../27-8-8`.

Run `./check` here with Lean 4.36 and Mathlib on LEAN_PATH.
