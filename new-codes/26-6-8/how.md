# A(26,6,8) >= 3612

Extend a Steiner system and then fill the other layer by local
search in a conflict graph. I tried point extensions on quite a few
codes, including several good smaller codes from group orbits, but
most did not improve any records. Here the starting code is itself
very good and unusually structured; the remaining problem is sparse.

I used S(5,7,28), generated as in 29-6-7: on GF(27) plus infinity,
form compatible orbits on 7-sets under the affine semilinear group,
then find an independent collection of total size 4680. Drop blocks using any positions after position 25,
then append a common new point to obtain **1900** words. Among
the 8-sets on the first 25 points, exclude all those containing
any 6-set in these blocks. The remaining candidates conflict when
at distance 2 or 4; build the graph using these two types of swaps.
(Complements are used internally to fix the order of enumeration.)

To find many mutually compatible words, I keep a list of free
vertices and a list of vertices with exactly one conflict with
the current solution; counts and XORs of selected neighbors let
me update them quickly. Greedily fill with free vertices, choosing
the least number of free neighbors in samples of four. Try to swap
in a vertex with one conflict, with preference for moves which free
another that can go in too. Sometimes instead sample a vertex with
two or more conflicts (preferably two), forcing it in and removing
all selected neighbors. Then greedily refill and repeat. The rate
of the latter perturbation decreases. Also, I used a soft tabu list
to encourage escaping from local optima: try not to reinsert a
displaced vertex in the next twice-(size of the single-conflict
list) steps, except for greedily chosen words or swaps searching
for a gain of one. Earlier attempts without tabu and with fixed
rates: one-in-three was too
hot, fixed one-in-five got quite close at length 29 (8145), reducing
the rate over the run worked better. Best addition found here:
**1708**. See `make` for seed and iteration count. Other lengths
using this method are independent searches, not shortenings of
this whole code.

## Refinement: 3608 → 3612

After building the 3608-word code above, I used a suggestion from
c4bfd2e based on the cap-four searches for 52-10-8 and 62-10-8. Use
all words within a **conflict budget** rather than fixing any part of
the code. `cap.cpp` takes a random seed and rounds (budget, steps,
perturbation denominator, stagnation limit); see `make`. At each round
build a graph on the current best solution and all words conflicting
with at most four of its words.
Edges are single and double point exchanges. Greedily fill, then
randomly swap in a vertex with one conflict, maintaining the entire
set of such vertices. Occasionally force in a vertex with two or three
conflicts instead. Restart after stagnation from the best solution,
randomly replacing it on ties. This lets modifications extend across
layers or orbit boundaries and includes non-improving intermediate steps.
