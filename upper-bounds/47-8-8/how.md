# A(47,8,8) ≤ 25474

Johnson shortening: fix a most frequent 1 and use the
46-8-7 result below, giving ⌊47·4336/8⌋ = 25474.
The Lean proof includes the argument from scratch.

At (46,8,7) a 4-subset is in at most one block, by distance.
By double counting extensions of a j-set to a (j+1)-set,
the caps on the numbers of blocks through 1, …, 4 points are
660, 88, 10, 1 (ordinary Johnson recursion).

Suppose the ordinary Johnson bound 4337 were attained.
Since 46·660 − 7·4337 = 1, all points except one are full.
Every pair containing a full point attains its cap since
45·88 = 6·660 (count pairs through that point, with multiplicity).
But **every** pair contains a full point, so the exceptional point
would also be full, a contradiction.

Checked with `lean -j1 Solution.lean` using CWBounds and Mathlib.
