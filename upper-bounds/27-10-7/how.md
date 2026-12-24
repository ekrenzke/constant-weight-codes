# A(27,10,7) ≤ 43

Lean proof with `import CWBounds` (`solution.lean`). Use the slack in
the Johnson column count to limit how many pairs meet exactly once.
Our lower bound for that number uses binary orthogonality, Fourier
analysis of private neighbours, and Turán's theorem.

## Lower bound

Make a graph on the codewords with an edge for intersection 1. Let E
count **ordered** edges. A maximum independent set R, size r, consists
of mutually orthogonal vectors of norm 1 over GF(2): only intersections
0 and 2 are left. Hence 1 ≤ r ≤ n for nonempty codes.

Call the vertices outside R outsiders. Each has ≥1 neighbours in R;
those with exactly one are called private. Let p be their number.
If r=n then all outsiders have at least **three** neighbours: in the
orthonormal basis R the expansion of an outsider is the sum of its
neighbours, so their count is odd and cannot be 1.

For each private y with unique neighbour x in R, take the residual
x+y. This is a nonzero even vector orthogonal to R. Different private
vertices yield different residuals: if x+y=u+v with y,v distinct
private vertices then y's seven positions lie in x,u,v, but y meets
each in at most two. Let D be the residuals together with zero,
s=|D|=p+1. Thus

    s ≤ a²,   a = 2^floor((n−r)/2).

Indeed, the complement has dimension n−r and contains an odd vector
when n−r is odd (all ones plus the sum of R). Lean counts distinct
encodings as sums with arbitrary combinations of R and, if n−r odd,
optionally the all-ones vector.

For every binary vector v put `F(v)=∑(u∈D) (−1)^(u·v)`. Orthogonality
of characters gives `∑(v) F(v)² = 2^n s`. But F is invariant under
adding elements of R or the all-ones vector, so each value F(v) for
v in D is counted at least `2^n/a²` times (using the same injective
encoding). Therefore `∑(v∈D) F(v)² ≤ a²s`. Sum `(F(v)−a)² ≥ 0` to get

    s² − 2B = ∑(v∈D) F(v) ≤ as

where B counts ordered pairs in D with dot product 1. For privates
with distinct neighbours in R the dot product of residuals equals
adjacency. Privates with the same neighbour x must form a clique
(else replace x by two of them), and their residuals are orthogonal.
Their groups contribute ≥`2 max(0,p−r)` ordered edges beyond B,
by summing `b(b−1) ≥ 2b−2` for group sizes b. Thus the ordered edge
count J on all outsiders satisfies

    2J ≥ s² − as + 4 max(0,p−r).

In addition if there are at least W outsiders, Turán on their induced
graph gives `J ≥ 2kW−k(k+1)r` with k=floor(W/r), since its independence
number is at most r. The proof deletes a minimum-degree vertex and
its neighbours (degree b: removes b+1 vertices, ≥b(b+1) ordered edges,
decreases independence number at least one) and uses
`b(b+1) ≥ 2k(b+1)−k(k+1)`.

Finally the edges to R give

    E ≥ J + max(2W,4W−2p,6W if r=n).

We also use outsiders with exactly two neighbours in R (doubles);
let t' be their count. Their residual vectors, sums with their two
neighbours, are odd and orthogonal to R. In any independent subset
of doubles these residuals are distinct: two with equal residuals
must have disjoint neighbourhoods (a common term cancels, giving
an impossible four-term dependency as for private vertices above).
Disjoint neighbourhoods give dot product 1 of the two doubles,
contradicting independence. Thus the independence number of the
doubles is ≤2^(n−r). By Turán with k=1 we have

    J ≥ 2t'−2·2^(n−r), so E ≥ J+2(3W−2p−t') ≥ 6W−4p−2·2^(n−r).

These inequalities suffice to prove, successively, the following
(size at least L, ordered edges at least M) implications:

    [(44, 73)]

For each, test r=1,…,n, taking W=L−r. Set G equal to the maximum of
the Turán bound on J and the previous M values for which W meets
the size threshold (or zero). If E<M then 2W+G<M and 4W−2(a²−1)+G<M
and 6W−4(a²−1)−2·2^(n−r)<M, and if r=n also 6W+G<M. In the cases left to check, we have
`s ≥ S = floor((4W+4+G−M)/2)` and direct evaluation gives

    2S ≥ a+4,
    2M ≤ 8W+5 + S² − (a+4)S + 4 max(0,S−1−r).

The right side is nondecreasing in S in this range. Substituting s
makes it at most 2E+1, contradiction.

## Upper bound

Each edge occurs in exactly one point link. In a link of size m,
write `z_j` for column counts excluding the common coordinate. Then
`∑z_j = 6m`, `∑z_j² + E_link = m²+5m` by counting overlaps. With
`q=floor(6m/(n−1))`, summing `(z_j-q)(z_j-q-1) ≥ 0` gives

    E_link ≤ s(m) = m²+5m+(n-1)q(q+1)−(2q+1)6m.

Since s(14) < 0, no link can have that many words (apply to a subset
if needed). A full link (m=13) has s=0, so E_link=0 and all z_j=3
(sum of squares of deviations from the mean). Write H for the number of full links.

At a non-full link, this forces z_j=3 at each of those H positions by
symmetry. Set t≤H and fix t of them; apply the same convex bound only
to the remaining r'=26−t positions with total b=6m−3t and
`q=max(0,floor(b/r'))`:

    E_link ≤ m²+5m−9t + r' q(q+1) − (2q+1)b ≤ (e−dm)/z.

Here the second inequality holds for all feasible m≤12 by direct
evaluation using `t,z,d,e` from this table. For full links
`z E_link ≤ e−dm+c`, so `z E≤27e−7dL+cH`. This gives E≤72 in all
cases, a contradiction.

    H        t   z   d    e   c
    0..2     0   1   4   48   4
    3        3   3  10  120  10
    4..8     4   1   3   36   3
    9        9   1   2   24   2
    ≥10     10   1   1   13   0
