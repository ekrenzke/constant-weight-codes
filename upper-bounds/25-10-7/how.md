# A(25,10,7) ≤ 31

Lean proof with `import CWBounds` (`solution.lean`). This argument concerns
weight 7 and maximum intersection 2; it arose from trying to bound the
number of intersection-1 pairs by the slack in Johnson's column count.

Use the graph on codewords with edges for singleton intersections; let
`E` count **ordered** edges and `P` count vertices of positive degree.
An independent set consists of mutually orthogonal vectors of norm 1 over
GF(2), so has size at most n. To turn this into a bound on the number L of
codewords, give the graph budget A E + 2 B P for integers A ≥ B ≥ 0. Then

    2(A+2B) (L-n) ≤ A E + 2 B P.

Indeed, while there is a vertex of degree k ≥ 2, deleting it drops the
budget by at least `2kA+2B ≥ 2(A+2B)`. When only a matching is left,
delete one endpoint per edge, again saving `2(A+2B)` each time.

The global budget is at most the sum of the budgets in all point links:
every singleton edge appears in exactly one link. In a link of size m,
write `z_j` for column counts excluding the common coordinate. Then
`∑z_j = 6m`, `∑z_j² + E_link = m²+5m` by counting overlaps. With
`q=floor(6m/(n−1))`, summing `(z_j-q)(z_j-q-1) ≥ 0` gives

    E_link ≤ s(m) = m²+5m+(n-1)q(q+1)−(2q+1)6m.

Since s(10) < 0, no link can have that many words (apply to a subset
if needed). For A=1, B=0, exact evaluation for m=0,…,9 gives

    A s(m) + 2 B m min(1,s(m)) ≤ 72 − 8m.

The left side bounds a link's budget. Hence the global budget is at most
`72n − 8·7L`; combining with the rank inequality gives the stated limit.
