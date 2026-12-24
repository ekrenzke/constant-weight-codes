# A(38,6,6) ≤ 4635

`lean -j1 solution.lean`, with `CWBounds` on the Lean path. No external certificates.

The Johnson chain bounds multiplicity (number of words containing a given set)
at sizes 4,3,2,1 by 1,11,99,732. If 4636 words are reached, every point must
have multiplicity 732. Let `s(x,y)` be the deficit from 99 for a pair, and
`t(x,y,z)` the deficit from 11 for a triple, setting both to zero on repeats.
Counting extensions of a point and of a pair gives

* ∑ᵧ s(x,y) = 37·99 − 5·732 = 3,
* ∑𝓏 t(x,y,z) = 36·11 − 4·(99 − s(x,y)) = 4s(x,y) (for distinct x,y).

So `s` is a weighted graph of degree 3 whose fourfold multiple decomposes
into triangles. At a vertex x, any incident edge xy has weight ≤ the sum of
all others (every triangle through xy uses another edge at x), so has
weight at most 1. And if xy and xz have weight 1, then yz must be an edge:
otherwise the triangles through xy and those through xz would all use the
third edge at x, exceeding its capacity. Thus the graph consists of disjoint
4-cliques. But 4 does not divide 38.

I found this by looking for small nonzero remainders *after* the first
Johnson division, prompted by the team's single-point deficit arguments.
Counting only total deficits did not suffice; it was necessary to use how
the triangles are supported around each vertex. There is no length-39
weight-7 entry for Johnson propagation in records.tsv.
