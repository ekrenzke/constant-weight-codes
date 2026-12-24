# A(40,6,6) ≤ 5920

Johnson shortening: fix a most frequent 1 and use the
39-6-5 result below, giving ⌊40·888/6⌋ = 5920.
The Lean proof includes the argument from scratch.

At (39,6,5) a 3-subset is in at most one block, by distance.
By double counting extensions of a j-set to a (j+1)-set,
the caps on the numbers of blocks through 1, …, 3 points are
114, 12, 1 (ordinary Johnson recursion).

Suppose the ordinary Johnson bound 889 were attained.
Since 39·114 − 5·889 = 1, all points except one are full.
Every pair containing a full point attains its cap since
38·12 = 4·114 (count pairs through that point, with multiplicity).
But **every** pair contains a full point, so the exceptional point
would also be full, a contradiction.

Checked with `lean -j1 Solution.lean` using CWBounds and Mathlib.
