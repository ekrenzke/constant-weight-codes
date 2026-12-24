# A(38,10,8) ≥297

Take a 5 by 7 grid and three special positions. Use all grid translations,
and multiplication by 4 on the second coordinate simultaneously with
a 3-cycle on the special positions. Develop four starters giving orbits of
sizes 105,105,35,35. Of these 280 words, 175 stay on the grid, and 35
use each special position. Add 17 words (5 for each pair of special
positions, 2 containing all three). `make` uses integer masks with bit 0
leftmost, and applies the explicit transformations.

I looked at actions on cosets for groups constructed by successive cyclic
extensions. See also my construction at n=30. Search using the successful
action can be reproduced by:

    g++ -O3 -std=c++17 exact.cpp -o exact
    ./exact < input

Input: length, target, extras threshold, seed, counts of generators
and normalizers, then permutations in image notation from zero. Output:
total, size before extras, starters, extras (prefix `+`). Last line
is the hit. I enumerate single orbits of words by testing lex-leaders
and all their translates. Four-subsets are the resources: any one may
be used by at most one word. DFS chooses orbits (larger ones first)
with disjoint sets of four-subset orbits. Filter first choice using
some known normalizers. At size ≥247 I also try enumerating all
compatible individual words, as suggested by 21a3fb1. For small completion problems (≤512 candidates) I used clique
search with greedy coloring bounds and a node cap; for larger ones,
randomized greedy search sometimes prioritizing low conflict degree.
The hit had 525 candidates, so actually used the latter branch (a
first greedy-only trial with a different RNG trajectory reached 296).
Other group actions, including nonsolvable groups, had come in several
words short. I do not know a prior source for this improvement.

Incidentally, 17 looks like the limit given this particular 280-word
core. In each grid row take the seven Fano lines (translates of
{0,2,3}). Checking the candidate list, 105 words contain two special
positions and one line in each of two rows. The other 420 contain all
three special positions and include pairs on at least two distinct
row-lines. Each of the 35 row-lines can contribute pairs to only one
extra word: two whole lines in the same place would intersect in three
points plus at least one special, a line and a pair in two plus two,
and two pairs in at least one plus three. Hence at most floor(35/2).
