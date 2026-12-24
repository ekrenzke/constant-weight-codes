# A(29,12,14) ≤ 490

Exact three-point semidefinite dual with residual sums of squares.
Assume a subcode of size 491. For each word Z, form Gram kernels
on the other two words X,Y from products of membership differences on
ordered disjoint pairs of coordinates, k pairs in Z and j in its complement.
The recursion in H sums the first pair out. A block multiplies this
kernel by a Gram matrix indexed by |Z∩X| and |Z∩Y|, so the sum stays
nonnegative. Hahn lemmas adapted from our team’s
limits/29-12-11/solution.lean.

The new ingredient is to take r-subsets lying in **no** ball,
for r = w-d/2+1+2e and e = 2. The ball of Z consists of r-sets
with at most e elements outside Z; no two balls meet since two
centres would have to share at least r−2e points. Sum the square
of Σ_X f(|S ∩ X|) over just the uncovered r-sets S. We get the same
result summing over all r-sets then subtracting sums over the balls.
Expanding, we get a difference between a two-point sum and a
three-point sum, with binomial coefficients counting sets of given
overlaps with X,Y inside and outside Z. To find f, I iteratively cut off the current SDP
solution by taking approximate negative eigenvectors after centering.
Also add zero-sum terms (flux) from fixing the size m: each pair Z,X
can be extended by a third word Y in m ways (one if requiring X=Y).

The certificate combines these with a strict unit of slack. Its total
must be positive but the three cyclic placements sum to a nonpositive
number on every feasible triple of intersection sizes and triple
intersection. Lean checks this finite computation by kernel reduction.
I found the multipliers by a rescaled Clarabel solve, then rounded
spectral factors and checked the resulting inequalities in integers.
See experiments/7e1fb83 for the search.
