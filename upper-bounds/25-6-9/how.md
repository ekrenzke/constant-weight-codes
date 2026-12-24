We connect the fifth and sixth coincidence moments using the structure
of the residual packing. Shorten on any five points: after removing these
we have m four-subsets of 20 points with pair intersections ≤1. Every
degree r is ≤6. Write D = Σ(6−r) = 120−4m and t = Σr(6−r). We claim

    m(30−m) ≤ 5t.

For m≤15 use t≥m(21−m) by counting intersecting pairs. For m≥29 use
t≥D(6−D). Otherwise a full point (r=6) sees 18 distinct neighbours,
so the sum of their deficits is at least D−6. There are at least
(4m−t)/6 full points, and any point is seen at most 3r times. Thus
(4m−t)(D−6) ≤ 18t, which implies the claim by m(m−15)(28−m)≥0.
Summing over all five-subsets gives

    0 ≤ 11340 M + Σ binom(a,5)(1−5(a−5)),

where M is code size, and the sum over ordered pairs (including the
diagonal) uses their overlap a.

For a second constraint, for any nine-subset J let x be the number of
codewords meeting it in at least eight points (≤1) and y the number
meeting it in seven (≤32: for each outside position, the omitted pairs
must be disjoint). Thus 32x+y ≤ 32+xy. Summing yields

    8960 M ≤ 32 binom(25,9) + 9 #{ordered pairs with a=6}.

Finally combine with the Delsarte inequalities of degrees 2 through 6,
proved as sums of squares of products of paired differences. The weights
in `offset` come from solving for constant off-diagonal coefficients.
They give a contradiction at M=12619, sufficient by taking a subcode.
