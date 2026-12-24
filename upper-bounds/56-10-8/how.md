# A(56,10,8) ≤ 4942

Johnson shortening: fix a most frequent 1 and use the
55-10-7 result below, giving ⌊56·706/8⌋ = 4942.
The Lean proof includes the argument from scratch.

At (55,10,7) a 3-subset is in at most one block, by distance.
By double counting extensions of a j-set to a (j+1)-set,
the caps on the numbers of blocks through 1, …, 3 points are
90, 10, 1 (ordinary Johnson recursion).

Suppose the ordinary Johnson bound 707 were attained.
Since 55·90 − 7·707 = 1, all points except one are full.
Every pair containing a full point attains its cap since
54·10 = 6·90 (count pairs through that point, with multiplicity).
But **every** pair contains a full point, so the exceptional point
would also be full, a contradiction.

Checked with `lean -j1 Solution.lean` using CWBounds and Mathlib.
