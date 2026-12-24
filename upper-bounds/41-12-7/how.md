# A(41,12,7) ≤ 28

Use `./check` here with Lean 4.36 and Mathlib on LEAN_PATH, or build the
modules in that script in order under `../../bounds/lean` and then check
`solution.lean`.

Restrict to 29 blocks of size seven. Any two meet at most once, so each
point has degree at most six. Let H flag degree six and D = max(0,5−degree).
If there are t heavy points, total D is t+2 by counting incidences. In each
block the sum of H is at most the sum of D since summing degree−1 counts
neighbors, at most 28. Equality means the block meets all others. Summing
over blocks gives 6t ≤ 4(t+2), so t ≤ 4.

* No heavy points: at least 39 of degree five, giving by duality a
  (29,8,5) code of size 39. This contradicts the bound 38 proved jointly
  in `../29-8-5` (ternary rank, relation classification and cubic moment);
  we import that proof's modules.
* A heavy point: its six blocks need at least one D each. As their remainders
  are disjoint, this takes all t+2 ≤ 6. Thus t = 4 and every block through
  any heavy point contains no other heavy point, has exactly one D and meets
  all other blocks. Deleting heavy points from such blocks leaves four
  families of six disjoint six-sets each. Across families any two sets
  meet exactly once. Use the first two families as rows and columns of a
  6×6 grid; the other two families are permutations in that grid, disjoint
  within each family and meeting exactly once across. This would give
  orthogonal Latin squares of order six.

The nonexistence proof by c4bfd2e normalizes the first permutation f₀ to
the identity and f₁ to four representatives by conjugation. Four more f's
and six g's are needed, each family taking all values at argument zero
exactly once. Check these ten choices by depth-first search with bitset
adjacency (same family disjoint, opposite overlap at most one), requiring g
candidates to meet f₀ and f₁ exactly once. The kernel checks the computation.
