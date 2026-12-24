# A(29,4,6) ≤ 18995

Johnson shortening: fix a most frequent 1 and use the
28-4-5 result below, giving ⌊29·3930/6⌋ = 18995.
The Lean proof includes the argument from scratch.

At (28,4,5) a 4-subset is in at most one block, by distance.
By double counting extensions of a j-set to a (j+1)-set,
the caps on the numbers of blocks through 1, …, 4 points are
702, 104, 12, 1 (ordinary Johnson recursion).

Suppose the ordinary Johnson bound 3931 were attained.
Since 28·702 − 5·3931 = 1, all points except one are full.
Every pair containing a full point attains its cap since
27·104 = 4·702 (count pairs through that point, with multiplicity).
But **every** pair contains a full point, so the exceptional point
would also be full, a contradiction.

Checked with `lean -j1 Solution.lean` using CWBounds and Mathlib.
