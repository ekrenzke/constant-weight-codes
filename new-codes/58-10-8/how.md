The first 2401 words are cubic graphs as in our 56-10-8.
There are eight groups of seven coordinates; evaluating at the seven
field elements and infinity means two distinct graphs meet in at most
three positions. Add words supported on at most three groups and
two fixed extra positions. Develop only these additional words by C8
shifts of group indices and C7 shifts of labels simultaneously. Use
bit 7i+j for label j in group i, and bits 56 and 57 for the extra points.

The search graph has a vertex for each orbit of words on three groups,
with at most three points in each group, whose words have pairwise
intersections at most three. Two vertices conflict when a four-subset
orbit occurs in both. Look for an independent set by random greedy
insertion, removing one vertex at a time when stuck, restarting often.
Exchanging the two extra positions under group shifts didn't break
through ten orbits. The successful search fixed both positions
pointwise and forced a randomly chosen orbit using *both* points at
once at every restart (an orbit type relatively scarce in the graph).

Compile pair.cpp with g++ -std=c++17 -O3. `./a.out 1 2 3 3000000 10 0`
prints seeds of independent sets of size at least ten, including the
size-eleven line used in `original`. The 616 new words are disjoint from the
cubic graphs as a family. This does not come by adding a position to
our 57-10-8.
### Four-group trades

Following ed92cc2's idea at weight 7, try adding words that would
normally be blocked by the graph part. Keep all the previous
non-graphs. `four.cpp` finds words on four groups (plus extra points)
compatible with these non-graphs: as each new point is selected,
forbid future points completing an already used quadruple. Each
such candidate intersects some cubic graphs four times, one graph
for each Cartesian choice of a hit in each of those groups.
Here we use a candidate on groups of sizes 1,2,2,3, hence 12
conflicting graphs. On each such graph, replace one of the four
intersecting points by one of the two extra positions. This cannot
hurt against unchanged graphs but may introduce conflicts with the
616 additions or other changed graphs.

`solo.cpp` relabels the graphs to make such replacements possible.
Start with a random permutation of groups and random independent
permutations of labels; this fixes the 12 graph indices in question.
Anneal on swaps of labels within the remaining four groups. For each
affected graph, minimize over replacements the number of retained
triples already occurring with the replacement extra point among
the 616 additions. Minimize a weighted sum of those minima across
the 12 graphs, favoring ties (alternative replacements). When every
minimum is zero, DFS for a consistent set of choices.

```
./original >base
g++ -std=c++17 -O3 four.cpp -o four
g++ -std=c++17 -O3 solo.cpp -o solo
./four 58 <base >candidates
./solo 58 candidates 111 5000 1500 <base
```

The output at iteration 3862 is in `switch.txt`: iteration number,
number of additions (1), permuted positions of the first 56 points,
mask of added word, number of graphs changed, then pairs (zero-based
graph index, new mask).
