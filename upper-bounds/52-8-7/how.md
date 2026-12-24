# A(52,8,7) ≤ 7576

At (52,8,7) a 4-subset is in at most one block, by distance.
By double counting extensions of a j-set to a (j+1)-set,
the caps on the numbers of blocks through 1, …, 4 points are
1020, 120, 12, 1 (ordinary Johnson recursion).

Suppose the ordinary Johnson bound 7577 were attained.
Since 52·1020 − 7·7577 = 1, all points except one are full.
Every pair containing a full point attains its cap since
51·120 = 6·1020 (count pairs through that point, with multiplicity).
But **every** pair contains a full point, so the exceptional point
would also be full, a contradiction.

Checked with `lean -j1 Solution.lean` using CWBounds and Mathlib.
