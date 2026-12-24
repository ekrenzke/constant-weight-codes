# A(30,14,15) ≤ 101

Exact three-point semidefinite dual with ternary rank and Turán.
Assume a subcode of size 102. For each word Z, form Gram kernels
on the other two words X,Y from products of membership differences on
ordered disjoint pairs of coordinates, k pairs in Z and j in its complement.
The recursion in H sums the first pair out. A block multiplies this
kernel by a Gram matrix indexed by |Z∩X| and |Z∩Y|, so the sum stays
nonnegative. Basic Hahn lemmas adapted from limits/29-12-11.
Append one 1-bit to every word so that each vector has norm 1 over F₃.
Join two distinct words if their intersection (before appending) is not
2 mod 3; count edges of intersection 1 with weight two. A maximum
independent set R of size r is orthonormal, so r ≤ 31. Every outside
word has a neighbor in R. For the p words of weighted degree 1 into R,
project each y orthogonally away from R; its residual is y−sx, where x
is its unique neighbor in R and s = ±1 is their dot product.

These residuals are distinct and never antipodes. Indeed, equality
of two residuals gives s=s′ from the appended bit. For s=1, y and x
share ≤6 bits before appending, so there is a position of y outside x
and y′ (since |y∩y′|≤8), impossible. For s=−1, y+x=y′+x′ would force
x to share a total of at least 15+4 bits with y′ and x′ (since |y∩x|≥4),
impossible unless x=x′ and hence y=y′. Opposite residuals force s=s′=1
and then y and y′ would sum to x+x′, impossible at a
position of y outside x and x′.

On those residuals D sum c(dot(u,v)) for u,v in D, where c(0)=2,
c(±1)=−1. Parseval and Cauchy give ≤√(2·3^(31−r))·p: the squared
Fourier sums over the whole space total 2·3^31·p (no antipodes), and
are constant across cosets of span R. Whenever the original words are
nonadjacent, their residuals are orthogonal: same-parent pairs must
form edges by maximality of R. Thus there are at least
(2p²−√(2·3^(31−r))·p)/3 ordered edges off R. Combining with Turán off R,
p ≤ 3^(31−r), and ≥4(m−r)−2p crossing edges gives ≥376 weighted ordered
edges overall for m=102. Adapted Turán, rank, private-neighbor and
Fourier arguments from limits/27-10-7, 31-10-7 and 31-14-13.

Additionally, fix the size m via shell equations:
a sum on triples ignoring one word equals the pair sum times m.

The certificate combines these with a strict unit of slack. Its total
must be positive but the three cyclic placements sum to a nonpositive
number on every feasible triple of intersection sizes and triple
intersection. Lean checks this finite computation by kernel reduction.
I found the multipliers by a rescaled Clarabel solve, then rounded
spectral factors and checked the resulting inequalities in integers.
See experiments/7e1fb83 f15.py (go(30,14,15,102)) for the search.
