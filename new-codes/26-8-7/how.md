Start with the Witt design S(4,7,23): 253 heptads, developed from
mask 147503 by square multipliers and translations mod 23. I looked
for simultaneous trades, as in my other attempts on lengths 27–32.

Insert twelve new words, each using two of three extra coordinates and
five old points not all in a heptad. Each hits five heptads in four
points each. Keep the 199 unhit heptads untouched. For every hit heptad
repair by deleting one shared point, appending the unused extra. This
strategy alone stalled at nine insertions under C3 (cycling extras),
and other symmetries fared even worse. The breakthrough was allowing
a second kind of repair: delete TWO shared points, add two extras
including the unused extra. This also lets one repair deal with hits
from insertions with different extra pairs.

Compile `g++ -std=c++17 -O3 wit9.cpp` and run `./a.out <perms` to
repeat the search. First line of perms is an order-three symmetry on
the 23 old points (zero based); remaining lines are symmetries
commuting with it for pruning. Generate four orbits of insertions,
requiring the first three orbits to admit single repairs alone (`ok`,
propagate deletion constraints on heptads meeting in triples). For
the full four, solve a compatibility CSP on all repair choices by
branching on the smallest remaining domain (`check`, `search`),
requiring the repairs to respect the symmetry too.

Output is `seed`: four insertion representatives, then 18 pairs
(old mask, repaired mask). Bit 0 is the first coordinate. Develop
everything by C3, cycling 23→24→25→23 alongside the given permutation.
Thus 253 − 54 + 54 + 12 = 265 words. `make` does this last step.

To see why it suffices to solve a CSP just on the hit heptads, note
that removing any number of points and replacing them by extras cannot
increase intersection with an untouched heptad. In each domain, enforce
compatibility with *all* insertions, including hits from more than one
orbit, and check compatibility within the proposed repair orbit. During
search, choosing a repair filters every remaining domain against all
three translates. In the solution, 45 repairs use a single deletion
and nine use two deletions. The twelve insertions all contain point 0.

I obtained the permutations by backtracking. For every mapped 4-set,
its unique containing heptad must map to the heptad through its image;
intersect these restrictions on the image of each unmapped point. For
the first permutation fix 0 and 1 and cycle (2 3 4), then extend by
fixed points and 3-cycles. For commuting permutations first permute the
fixed set, then map entire 3-cycles at once. Only the first permutation
is needed to expand the solution.
