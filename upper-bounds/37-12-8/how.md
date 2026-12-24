## Parity obstruction from the point Gram matrix

I tested the four-word semidefinite relaxation using two distinguished
words. At size 74 the matrices alone did not rule out a code, but
integer-rounding cuts on the numbers of other words through marked
points kept failing. Looking at the forced point multiplicities instead
leads to a short obstruction; no SDP is needed to verify the result.

Write `L` for the Gram matrix of the columns of the binary word array,
so `Lxy` counts words through both x and y. Fix x and let `r = Lxx`.
The row sums to 8r. The sum of squares of the row counts the intersection
sizes over all ordered pairs of words through x, so is at most
`2r²+6r`. By Cauchy on the 36 off-diagonal entries, it is at least
`r²+(7r)²/36`, hence `r ≤ 16`. This gives size at most 74; for size 74
every r is 16. Now the off-diagonal entries sum to 112. Integer rounding
(`a² ≥ 7a−12`) forces each to be 3 or 4, with four 4's, and forces
equality in the intersection bound. Thus distinct words meet in 0 or 2.

Consequently `L²` is zero modulo 2 (the word Gram is even). But
`L = 3J + 13I + E` with E the adjacency matrix of a 4-regular graph.
Squaring modulo 2 gives `E² = J + I`: every two distinct vertices have
a common neighbor. This is impossible since E² has row sum 16, not even
36. Lean expands these products as integer sums and uses divisibility.

The statement is `solution` in `solution.lean` importing `CWBounds`.
