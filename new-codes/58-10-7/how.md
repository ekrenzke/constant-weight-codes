Use a pair-model trade, then two coordinated array trades. The starting
point is start/58-10-7 (Brouwer-type OA with 108 additions). Keep its
56 words with an extra, then random walk the remaining 52 additions.
At each step remove two to seven and find a compatible replacement
set by backtracking in shuffled order. Record pairs of 3+3+1 targets
compatible with each other and the 108 additions; boost pairs with
common singleton. There were none compatible with one another when
keeping all of start's additions (single-target switch gave 621).
`trade` gives the sets removed then added as indices into W, the list
of possible 4+3 additions compatible with the original 56 specials.

For the quadratic graphs, use the same polynomial as in my 60-10-7:
u+(u+v)t+ct(t+1) at 0..5, and c at infinity, in GF(8) mod X^3+X+1.
Any three evaluations determine a graph; any pair of graphs meet in at
most two points. No graph hits a two-group addition three times. Each
3+3+1 target hits nine graphs in three points. Anneal the target choices,
assignment of groups and permutations of symbols to find substitutions
on the graphs in conflict. Drop one hit and add an extra, or allow
dropping two points (including a hit) and adding both extras. For each
dropped set and extra choice, check that no retained pair is in one of
the 56 specials containing any chosen extra. Penalize graphs without
options and pairs with unavoidable conflicts, then solve for mutually
compatible choices by backtracking. Here both targets hit two graphs
in common, so only 16 changes. `seed` gives two target masks, column
groups/permutations, then changes (graph u+8v+64c, extras mask, omitted
columns). Zero based throughout. Not obtained by a length change.

To repeat the search (shuffle order may depend on standard library):

    tail -n +513 ../../start/58-10-7/code.txt >init58
    g++ -O3 -march=native vary2.cpp -o vary2 && ./vary2 <init58
    g++ -O3 -march=native dyn58.cpp -o dyn58
    ./dyn58 58 mm135 2 1 3000 12000 7589 <zz135 >seed2
