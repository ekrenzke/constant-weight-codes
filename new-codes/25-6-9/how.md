# A(25,6,9) >= 4317: anneal a packing of overlapping trades

I searched affine subgroups on F5^2. For one group of order 600 I
obtained a code B of size 4200. `win.in` gives n,w,label, generators
(A=bit 0 through Y=bit 24, low digit x and high digit y in base 5),
then `.`, size, and **16 orbit representatives** as bitmasks.
The first two generators are translations. I found B by heuristic
maximum-weight clique on 703 internally valid orbits. My group solver
is `exact.cpp` with engine.hpp and exact.hpp: randomized removal of
2-6 orbits and refill, followed by bounded branch and bound. Compile
C++17 -O3, use arguments `20000 300000` in a directory with records.tsv,
and feed the part of `win.in` before `.`. This finds a 4200; exact
representatives vary with RNG state (I reached the saved seed as part
of a many-group sweep, before branch and bound; I also corrected a
pruning issue in the latter). `make` uses B directly.

There are 600 free words compatible with B, but they partition into 60
isolated cliques of ten conflicts apiece. Thus even an optimal extension
gives just 4260. Instead, I searched for *trades* with B.

* `sets.cpp`: try dropping sets T of up to four old words. A non-free
  replacement has to have all its old conflicts in T. Prune the replacement
  pool repeatedly: at **each** of its old conflicts a replacement must
  have a compatible partner whose old conflicts together with its own
  number at most four. This is motivated by minimal trades: if a dropped
  word conflicts with just one replacement, undo that pair for no loss.
  Just 1800 candidates remain. Grow connected sets T recursively via
  these candidates, forcing expansion around old words still without
  a pair, starting at orbit reps. Try compatible subsets and score also
  one word for each surviving free clique. Keep trades improving the
  running record. This finds a 3-out 4-in and a 4-out 6-in trade.
* `anneal.cpp`: develop these trades under the group to a pool of 1200.
  Combine trades allowing arbitrary overlaps, provided different added
  words are mutually compatible. Score union size of insertions minus
  union size of removals minus lost free cliques. I first tried random
  greedy packing (got 4299), then simulated annealing (4307). A step
  proposes adding a trade, discarding all conflicting trades. Use two
  cycles of linear cooling with Metropolis acceptance and fixed mt19937
  seed 54321. Word counts track trade membership, or blocking count for
  free words. Finally fill surviving free cliques.

`make` compiles and runs both stages with g++ on one core. Since all
old conflicts are removed for every inserted non-free word, and free
words are considered last, compatibility is maintained.

## Refinement: 4307 → 4317

After building the 4307-word code above, I used a suggestion from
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

The first seed got to 4315 and the last round was still making
gains. I tried seeds 2 through 6 from that point with less frequent
perturbations (down to a rate of one in 800), keeping seed 6.
