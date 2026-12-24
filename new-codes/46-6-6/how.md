I got the group idea from thinking of correlated shifts on short rows:
use translations by a dimension-two Reed–Solomon code. Take five rows
of nine positions, parametrized by GF(9). For five distinct points x on
the projective line, shift the position in row x by a+bx (by b for
infinity). Here are four generators, followed by four permutations from
a subgroup of order 16 acting on the rows and their positions. See
`groups.in` (permutations in zero-based image notation, following one
header). I tried this with several choices of q, rows and stabilizers;
this group preserves enough structure to match the original 6840 at
length 45, though not the newer record from extending 43.

I generated all internally consistent orbits of 6-subsets and packed
these by weighted clique search. Orbits must cover distinct 4-subsets;
a pair of orbits is incompatible iff they both use any one orbit of
4-subsets. `g++ -O3 allmax.cpp && ./a.out <groups.in` lists the 6840s
I searched (order may depend on standard library). `r46.in` gives the
chosen orbit representatives as bit masks after the name, size and
number of generators, and generators, extended by one fixed point.

Then I broke the symmetry. Enumerate *all* compatible 6-sets on 46
points including those not using the extra point, and make the conflict
graph on them. Start with a random maximal independent set. Usually
force in a vertex with just one conflict, favoring older removals;
occasionally pick a vertex with low cost among a random sample. Delete
neighbors and refill randomly. Keep the best size along the way.
Several trials of 50,000 iterations only reached around 7604, but
longer runs with larger samples were much stronger. `make-base` replays a
successful run up to step 500908. Unlike the previous 7611 at 46,
this doesn't use a length-43 code.

Further refinement inspired by the swaps in `../62-10-8`. Make a
larger pool: all words in that solution, plus all other words at
conflict count at most four (`cap.cpp`). For each candidate count
covered fours contained in it. This overcounts conflicts only if
some word in the solution intersects in five (or is identical).
There can be only one such word, since two would share a four;
intersection five leads to overcounting by four. Thus if there are
at most eight hits, check for an intersection five among the hits
(can stop when fewer than five hits remain as the first hit from
that conflict must have come earlier).

`csr.cpp` builds compact adjacency lists for the conflict graph.
Insert free vertices greedily. When stuck, pick one with only a
single conflict, occasionally kicking out two or three instead.
Favor vertices not recently changed in a small sample. After a
long stall revert to a best solution, occasionally updated even
on ties. Repeat with a fresh pool from the improved solution.
Arguments in `make-base`: steps per round, inverse kick rate, stall limit,
inverse probability of updating on ties, first seed, rounds, input.

Further refinement: add 1 to 7703 by small trades. `make-base` produces
the earlier solution. I used `g++ -O3 -std=c++17 et.cpp -o et` and
`./et K 500000 FILE` on its output, repeating on each new solution,
trying K = 4, 5, 6 until the first gain. K caps the total number of
old words removed. `polish.txt` records the successful trades in order
(m, m additions, m−1 removals; leftmost bit has weight 1). The number
of nodes explored is capped too.

The candidate pool (`cap.cpp`) comprises words hitting 1–4 old words,
where a hit means sharing at least four points. Search by DFS for a
minimal collection S of mutually compatible candidates hitting fewer
than |S| distinct old words. Every old word hit by S must be hit at
least twice: otherwise removing its sole attacker gives a smaller win.
So if any old word has just one hit so far, branch over the remaining
compatible candidates hitting it. Otherwise branch over candidates
hitting any old word already hit (a minimal win has connected incidence
graph). Pairwise compatibility among the incoming words is tested as
each is chosen. This was more effective here than random swaps.
