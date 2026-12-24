# A(30,14,13) ≤ 77

Exact three-point semidefinite dual.
Assume a subcode of size 78. For each word Z, form Gram kernels
on the other two words X,Y from products of membership differences on
ordered disjoint pairs of coordinates, k pairs in Z and j in its complement.
The recursion in H sums the first pair out. A block multiplies this
kernel by a Gram matrix indexed by |Z∩X| and |Z∩Y|, so the sum stays
nonnegative. Also sum (score-q)(score-q-1) ≥ 0 over r-subsets;
the score of a subset is the number of codewords meeting it
in either one or two points. Used (r,q)=(2,53),(3,59).
Hahn lemmas adapted from limits/29-12-11/solution.lean.

No additional local integer scores needed in this instance.

Also add a zero-sum term using the exact size m. For a, b, c
the sizes of Z∩X, Z∩Y, X∩Y respectively, and v a table of
integer multipliers, this is v[a]+v[b] minus (on X=Y only) 2m v[a].

The certificate combines these with a strict unit of slack. Its total
must be positive but the three cyclic placements sum to a nonpositive
number on every feasible triple of intersection sizes and triple
intersection. Lean checks this finite computation by kernel reduction.
I found the multipliers by a rescaled Clarabel solve, then rounded
spectral factors and checked the resulting inequalities in integers.
See experiments/7e1fb83 for the search.
