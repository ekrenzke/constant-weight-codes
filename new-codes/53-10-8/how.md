Use eight groups of seven labels, one group per element of GF(7) plus
infinity. A cubic graph contains a polynomial's values in the finite
groups and the cubic coefficient at infinity. Distinct degree ≤3
polynomials agree at most three times counting infinity: equal leading
coefficients drop the degree of the difference.

Delete these (group, label) points: (0,0), (4,5), (5,1).
Keep all 1512 avoiding cubic graphs (any ≤4 evaluations are independent).
Anything using just three groups hits each graph in at most three
points. The problem then is how many such extras we can mutually pack.

This uses d5a5a94's starter search, with an independent implementation
of the subsequent extra-word local search. Start with eight orbit
representatives giving a packing of 448 extras on 56 points under
simultaneous shifts of group indices and of internal labels. See
`../56-10-8/how.md` and `../56-10-8/discovery/` for this search: line
16504 of the generated `ties` is the packing used here. In particular
this one has five single-conflict orbits to begin with, before any
shortening. It emerged in my screening of the promising cases (≥3
one-conflict or ≥22 two-conflict orbits) at length 53. The earlier
search with 51 starters from the length 55 work was less effective.

21a3fb1's staged swaps around that starter gave 336 extras, and
alignment as below raised that to 337. A fresh implementation now
gets 337 before alignment (`sw.cpp`, as at 54). Arguments: deletion
bitmask (bit 7g+i for group g, label i), first and last RNG seed,
target extras. Filter to words of types 3+3+2 and 4+2+2 with at most
a given number of conflicts against the current solution, only counting
conflicts sharing at least two support groups. Build the exact conflict
graph on these and the current solution. Greedily add free words; else
swap in a random word with one conflict, occasionally two or three,
rolling back to the best after a stall. Start each stage from the best
in the last and use filter limits 1,2,2,3,3,3. Tried seeds 1..13; the
latter got 337. `make` runs that seed. Not by shortening another landed
result.

### Alignment after drifting among ties (1849 to 1850)

After the construction above run `drift.cpp`, invoked by the old `make`.
As at length 48, keep the 1512 graphs up to permutation of groups of
equal size and permutation of surviving labels in each group; thus
nothing changes for words supported on ≤3 groups. The graph side admits
42 possible single additions on four groups, necessarily taking 3+3+1+1
points on four *full* groups. To see this computationally, `collect`
tries points in increasing order and prunes whenever a point would
complete a quadruple in a graph or bring in a fifth group.

Rather than check alignment only at the end, include such four-group
words in a new conflict graph for swaps among extras. Generate all words
on 2–3 groups conflicting with ≤3 current extras and all words of the
above four-group type conflicting with ≤2 (57 have only one conflict).
Conflict means intersection over three; additionally put a clique on
all four-group words to start with an alignment problem of size one.
Insert free words, else swap one in, deleting its one or occasionally
two or three blockers. Restart every 2000 iterations. Upon reaching 338,
match the sole four-group addition to the first possible one on the
graph side by matching groups by size and inclusion count, then labels
within groups by inclusion. Output permuted graphs plus the 338 extras.

### 339 extras without alignment (1851 total)

Instead of running `drift.cpp` after `sw.cpp`, refine the 337 extras
as at 54. `param.cpp` uses the same pair filter, caps 3344, 400000
steps per stage, stall interval 1000. Tested seeds i=1..5 with inverse
kick rate 13i. Seeds 3 and 5 gave 339 (both without using alignment).
`make` now runs seed 3, using `replay` to start from the ≤3-group words
in the intermediate code from `sw.cpp`. Applying `drift.cpp` on top of
both 339 solutions did not help. Not a shortening of a landed result.
