# A(24,6,10) ≥ 4312: trade annealing with exact refill

I sampled subgroups of M24. One action of order 336 (point orbits
16+7+1) gave a packing of 4244 by maximum-weight compatible orbit
search. I didn't manage to trade up from that; a **smaller** packing B
of size 4228 turned out to be more useful. `win.in` lists n,w,label,
two generators (letters A..X = bit positions 0..23), `.`, size, then
18 representatives as decimal bitmasks. For the orbit search, compile
`extend.cpp` with g++ -std=c++17 -O3 and feed the part before the `.`
as input with arguments `13500000 3452 4301 200`. It prints promising
packings including this one. It keeps orbits internally at distance
at least 6, annealing subsets by dropping 2-6 orbits and refilling.

There are 266 free words compatible with B. Their conflict graph has
14 components of 19 vertices, with maximum independent set of size 4
in each, so a pure extension gives only 4284. I adapted my method
from 25-6-9 to **overlapping trades** plus exact component solves.

1. `sets.cpp`: grow a set of up to five dropped words from B, starting
   at orbit representatives. Look for one more insertion than deletion,
   ignoring the free words. Candidates whose old conflicts all lie in
   the dropped set can be inserted as long as they're mutually compatible.
   Prune candidates with `filter.hpp`: at each old conflict, try to find
   a compatible partner within the same deletion budget. This is motivated
   by minimal trades: if a dropped word had just one replacement conflicting
   with it, we could undo the pair for no loss. There are DFS cutoffs; I
   don't need all trades. Keep just trades with ≤3 deletions (larger pools
   seemed to make the next search harder).
2. `anneal.cpp`: develop those patterns under the group, yielding 5152
   trades. Propose a random trade, throwing out conflicting trades. Score
   union size of insertions minus union size of deletions plus optimal
   free refill. Compute that last term by a lookup per 19-vertex component:
   a bitmask stores which vertices are not blocked by any current insertion;
   for every mask precompute an optimal independent set by taking or not
   taking the lowest available bit. Word membership counts track overlaps,
   and separate counters track blockages of free words. Use Metropolis
   acceptance with linear cooling; after the first cycle, frequently
   restart from the best trade collection so far. This restart scheme
   was important: in earlier runs without it I only tied 4301.

`make` starts from B and reproduces both numbered steps on one core.

## Refinement: 4306 → 4312

After building the 4306-word code above, I used a suggestion from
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

Initially reached 4311 on the first seed. I kept the result of
120000 steps on seed 1 and tried seeds 2 through 8 from there,
starting with more frequent perturbations and cooling over three
rounds. Seed 7 gave one more gain.
