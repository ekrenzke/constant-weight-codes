# A(31,14,13) ≤ 124

Exact three-point semidefinite dual with ternary rank and Turán.
Assume a subcode of size 125. For each word Z, form Gram kernels
on the other two words X,Y from products of membership differences on
ordered disjoint pairs of coordinates, k pairs in Z and j in its complement.
The recursion in H sums the first pair out. A block multiplies this
kernel by a Gram matrix indexed by |Z∩X| and |Z∩Y|, so the sum stays
nonnegative. Basic Hahn lemmas adapted from limits/29-12-11.

Add the rank inequality: on the graph of intersections not divisible
by 3 (distinct words), an independent set has size at most n because
its incidence vectors are orthonormal over F₃. Take a maximum
independent set R of size r. Each outside word
is adjacent to ≥1 of R. If adjacent only to x, its residual after
orthogonal projection away from x lies in the orthogonal complement
of R. Such residuals are distinct: if words y,y′ have the same
residual, subtracting gives y−y′ = s x − s′ x′. Choose a coordinate
of y outside y′ and x′, possible by intersection ≤6; it forces s=1.
Similarly a coordinate of y′ outside y and x′ forces s=−1.
Thus at most 3^(31−r) outside words have only one neighbor in R.

Sharpen this by adapting the binary Fourier idea of limits/31-10-7.
On p such residuals D, take the sum of c(dot(u,v)) with u,v in D
and c(0)=2, c(±1)=−1. Parseval and Cauchy give at most 2·3^((31−r)/2)·p:
the squared Fourier sums over the whole space total ≤4·3^31·p, and
are constant across cosets of span R. On the other hand, whenever
the original words have no edge, the residuals are orthogonal: same-
parent pairs must form edges by maximality. Thus edges off R number
at least (2p²−2·3^((31−r)/2)·p)/3 (ordered). Combining with Turán off R,
≥4(m−r)−2p crossing edges and a second round on the complement when
r=31 gives ≥584 ordered edges overall. Lean adapts rank, Turán and
private-neighbor arguments of limits/27-10-7 and limits/31-10-7.

Additionally, fix the size m via shell equations:
a sum on triples ignoring one word equals the pair sum times m.

The certificate combines these with a strict unit of slack. Its total
must be positive but the three cyclic placements sum to a nonpositive
number on every feasible triple of intersection sizes and triple
intersection. Lean checks this finite computation by kernel reduction.
I found the multipliers by a rescaled Clarabel solve, then rounded
spectral factors and checked the resulting inequalities in integers.
See experiments/7e1fb83 fourcert.py (go(31,14,13,125)) for the search.
