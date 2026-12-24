# A(26,10,7) ≤ 35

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

Excluding these two exceptional ranks, the inequalities suffice to prove, successively, the following
(size at least L, ordered edges at least M) implications:

    [(36, 49)] except for r=16,18, handled separately below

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

Since s(11)<0, every link has m≤10. Then E_link≤60−6m, with
equality possible only for m=9 or 10. Thus, assuming exactly 36 words
(take a subset if necessary), E≤26·60−6·7·36=48. We have already
ruled this out except possibly for r=16,18.

## Extremal configurations

We'll use another consequence of Parseval. For two sets X,Y of vectors
orthogonal to R such that every member of X is orthogonal to every
member of Y, we have |X|·|Y| ≤ 2^(n−r). Indeed take F defined for X
instead of D: it equals |X| on all shifts of Y by sums of elements of R.
Thus if X itself is totally isotropic (all dot products zero), |X|≤a.
Also, if a linear functional takes both values on X, then each value
occurs at most a/2 times. Either fibre, together with its translate by
a vector in X valued 1, is again totally isotropic.

### r=18, a=16

W=18 implies J≤2p−24, hence p≥12. Also p≤16 by the Fourier bound
on J. Choose a largest independent set of private neighbours T; then
|T|≥p−J/2≥12. Their residuals together with zero form a totally
isotropic set X of size ≥13. For any private residual v, at most
J/2≤4 members have dot product 1 with v; this leaves >8 members
with dot product 0, so all must have dot product 0. Therefore X∪{v}
is itself totally isotropic, and we can repeat this argument with any
other private residual u (the dot product with v can be nonzero only
for an edge). Thus D is totally isotropic, giving p≤15. Equality would
mean each coordinate is used either 0 or 8 times, but 15 residuals of
weight 12 have 180 ones, not divisible by 8.

With p≤14, some double y must exist (otherwise E≥2(54−2p)>48).
Its residual δ has dot product 1 with at most J/2+2 members of X:
y sees at most J/2 outsiders and each of its two neighbours in R sees
at most one member of T. So at least 23−p members of X are orthogonal
to δ. Apply Parseval to this subset and Y=D∪(δ+D); the union is
disjoint because δ is odd. But (23−p)·2(p+1)>256, impossible.

### r=16, a=32

Turán with k=2 forces E=48. Equality implies the graph consists of
12 single edges and 4 triangles. Indeed deleting one vertex gives
degree ≤2. Deleting a closed neighbourhood of size b+1 leaves
independence number ≤15, hence removes ≤4b−2 ordered edges. This
rules out degree zero; at vertices of minimum degree the neighbourhood
is a clique disjoint from the rest since b(b+1)=4b−2. The same applies
to the degree-two vertices once the degree-one vertices are paired.

Form X from zero and the 24 sums of endpoints of edges. All sums are
distinct (no four-term dependency), and orthogonal to every word since
endpoints have identical closed neighbourhoods. Thus X is totally
isotropic. There are 8 low points (link size 9, with 6 ordered edges)
and 18 full points (size 10, no edges) by equality in the upper bound.
Each low link L has degree sum at least 9, so there is an edge crossing
its boundary. Thus the coordinate of X at that point is nonconstant,
and it is 1 at least 25−16=9 times. Hence the degree sum in L is ≥15.
All 8 low links together contain ≥48 incidences with degree-two words
and ≤24 with degree-one words. But each degree-one word contains a low
point (its unique edge cannot meet at a full point) and the number of
low points it contains is even (sum of its intersections with the other
words is odd, equal to 7·9 minus this number). That demands ≥48 low
incidences with degree-one words, impossible.
