# A(38,4,5) ≤ 14340

At (38,4,5) a 4-subset is in at most one block, by distance.
By double counting extensions of a j-set to a (j+1)-set,
the caps on the numbers of blocks through 1, …, 4 points are
1887, 204, 17, 1 (ordinary Johnson recursion).

Suppose the ordinary Johnson bound 14341 were attained.
Since 38·1887 − 5·14341 = 1, all points except one are full.
Every pair containing a full point attains its cap since
37·204 = 4·1887 (count pairs through that point, with multiplicity).
But **every** pair contains a full point, so the exceptional point
would also be full, a contradiction.

Checked with `lean -j1 Solution.lean` using CWBounds and Mathlib.
