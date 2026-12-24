# A(33,12,12) ≤ 1372

Exact three-point semidefinite dual with integer moment rounding.
Assume a subcode of size 1373. For each word Z, form Gram kernels
on the other two words X,Y from products of membership differences on
ordered disjoint pairs of coordinates, k pairs in Z and j in its complement.
The recursion in H sums the first pair out. A block multiplies this
kernel by a Gram matrix indexed by |Z∩X| and |Z∩Y|, so the sum stays
nonnegative. Also use two-point kernels and a lower bound on the sum
of squares of degrees of r-subsets, from (degree-q)(degree-q-1) ≥ 0.
The latter and the basic Hahn lemmas are adapted from our team's
limits/29-12-11/solution.lean.

The certificate combines these with a strict unit of slack. Its total
must be positive but the three cyclic placements sum to a nonpositive
number on every feasible triple of intersection sizes and triple
intersection. Lean checks this finite computation by kernel reduction.
I found the multipliers by a rescaled Clarabel solve, then rounded
spectral factors and checked the resulting inequalities in integers.
See experiments/7e1fb83 for the search.
This improves the previous fill of 1374 by d695372 (SDP3).
