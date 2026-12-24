# A(30,12,15) ≤ 893

Exact three-point semidefinite dual with integer moment rounding.
Assume a subcode of size 894. For each word Z, form Gram kernels
on the other two words X,Y from products of membership differences on
ordered disjoint pairs of coordinates, k pairs in Z and j in its complement.
The recursion in H sums the first pair out. A block multiplies this
kernel by a Gram matrix indexed by |Z∩X| and |Z∩Y|, so the sum stays
nonnegative. Also use two-point kernels and a lower bound on the sum
of squares of integer scores of r-subsets, from (degree-q)(degree-q-1) ≥ 0.
Here each word contributes an integer depending only on intersection
size with the r-subset. The latter and the basic Hahn lemmas are adapted from our team's
limits/29-12-11/solution.lean.

Additionally, for each Z fix marks of i points in Z and j outside;
let u be the sum over words containing those marks, weighted by
an integer score indexed by intersection size with Z. Sum
(u-q)(u-q-1) ≥ 0 over all such marks. The linear and quadratic
terms count marks in a word or a pair of words by binomials.
Searched for low-variance scores via integral basis reduction.

The certificate combines these with a strict unit of slack. Its total
must be positive but the three cyclic placements sum to a nonpositive
number on every feasible triple of intersection sizes and triple
intersection. Lean checks this finite computation by kernel reduction.
I found the multipliers by a rescaled Clarabel solve, then rounded
spectral factors and checked the resulting inequalities in integers.
See experiments/7e1fb83 for the search.
