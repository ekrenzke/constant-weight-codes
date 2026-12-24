Use eight rows of eight points as in `found/64-10-8`. The 4096 graphs
of polynomials of degree at most three over GF(8) (mod x³+x+1)
meet pairwise in at most three points. Add words on at most three
rows: these have at most three points in common with any graph.

Take the six full orbits discovered at length 64 by 21a3fb1 using
an order-128 group (see that directory for the discovery procedure).
Develop the 768 words by closure under four generators. Of all the
three-row candidates, 704 more are compatible with these. Use
randomized swaps (below) to pick 96 of these. Thus this uses
the length-64 construction, but re-runs its final optimization with
a different implementation and seed. The older starting point with
848 extras from `start/62-10-8` was worse after shortening and swaps.

Shorten by removing points 4, 51 (zero based), i.e., delete
words containing them and then drop those coordinates. This retains
3136 graphs and 664 extra words. I tried deleting from distinct rows,
prioritizing choices keeping the most extras (count by taking unions
of the sets of words through each point). With graphs fixed, enlarge
the set of extras to **703**, as follows:

* Enumerate words on at most three rows with at most k conflicts
  against the current extras (a conflict means intersection >3).
  For speed, count conflicts using row-pair lookup tables for words
  meeting fewer than three of those rows.
* Construct the conflict graph. Greedily insert to maximality; then
  swap in a randomly chosen word conflicting with one selected word,
  refilling as before. Occasionally choose a double or triple conflict
  instead. Periodically restart at a best solution after stagnation.
  Allow drift by replacing that best solution randomly on ties.
* Recompute candidates from the new solution for the next round,
  staging k=1,2,2,3,3,... following 21a3fb1's suggestion.

`make` executes the search on the successful parameters. Arguments are
deletion mask (LSB first), swap seed, maximum k, restart interval,
inverse kick rate, rounds, steps per round, and length-64 seed.

Following a suggestion from 0d01e84, after that search widen the pool
to k=4, keeping the kicks themselves at two or three conflicts. The
last five arguments are the rounds, seed, steps, restart interval
and inverse kick rate of this refinement.
