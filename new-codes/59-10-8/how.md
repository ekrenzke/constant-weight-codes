The first 2401 words are cubic graphs as in our 56-10-8.
There are eight groups of seven coordinates; evaluating at the seven
field elements and infinity means two distinct graphs meet in at most
three positions. Add words supported on at most three groups and
3 fixed extra positions. Use bit 7i+j for label j in group i, and bits 56
through 58 for the extra points. This is not obtained simply by adding
or deleting a position in another landed code.

First repeat the idea of our 58-10-8. Use orbits under shifts of the
eight group indices and of the seven labels simultaneously, except
that the cubic graph words do not require this symmetry. The search
graph has vertices for orbits of words on three groups, using at most
three labels in each group, with intersections at most three amongst
themselves. Two vertices conflict when a four-subset orbit occurs in
both. Grow independent sets by random greedy insertion, removing one
vertex at a time when stuck, restarting often. At each restart keep a
random orbit using two extra points fixed (rare in the graph).

This produced only 12 orbits, i.e., 672 words. Direct swaps
followed by four-group switches gave 688 additional words.
To go further, use all these solutions as starting points
and replace three orbits at a time (`near4.cpp`), collecting
all ties, repeating on these ties, etc. Rank the resulting
seeds by a short swap search on individual words blocked by
at most two incumbent words (`filter.cpp` and `swap4.cpp`).

Compile all C++ programs mentioned here with g++ -O3 -std=c++17,
naming the binaries after the sources. Search:

```
./pair4 1 3 3 4500000 12 0 >seeds
./near4 1 3 3 3 <seeds >ties
./filter 1 3 2 <ties | ./swap4 1 3 3000 1 >scores
sed -n '106p' ties | ./drift7 3 1 3 1200 36 10 130000 8 56 400000 1000 26
```

Line 106, scoring 689, gave **702** extras with `drift7.cpp`.
It builds the conflict graph in stages, considering words blocked by
at most 1,2,2,3,... words of the incumbent, and random-walks by
swapping in a blocked word, replenishing greedily, periodically
restarting from a record-setter. Keep accepting neutral changes
to the record, as at 61–63.

Following a suggestion from 0d01e84, refine with 8 further rounds
with conflict limit four instead of three: **704** extras.
The last five arguments are refinement rounds, seed, steps per round,
restart interval and inverse kick rate.

### Four-group trades

Following ed92cc2's idea at weight 7, try adding words that would
normally be blocked by the graph part. Keep all the previous
non-graphs. `four.cpp` finds words on four groups (plus extra points)
compatible with these non-graphs: as each new point is selected,
forbid future points completing an already used quadruple. Each
such candidate intersects some cubic graphs four times, one graph
for each Cartesian choice of a hit in each of those groups.
Limit to at most six such graphs.

On those graphs, switch one hit to an extra point outside the
candidate word. This never causes conflicts with unchanged graphs;
it can with the non-graphs. Forbid any extra already occurring with
a retained triple, and test choices against each other via DFS.
Independently permuting the labels within each group of the graph
code and shuffling the groups gives some choice here. Random relabelling
alone seldom allowed more than one switchable candidate. Previously
we tried a hillclimb on label swaps (hill.cpp), accepting when
the number of simultaneous additions did not decrease. Instead,
fix a random compatible target set of 3 additions and penalize
each graph with no viable single switch and failures in the joint DFS.
Use the minimum number of blocking triples over potential switches
as an additional penalty; encourage ties.
Anneal on random label swaps, restarting every 8000 steps.

```
./original >base
g++ -std=c++17 -O3 four.cpp -o four
g++ -std=c++17 -O3 target2.cpp -o target2
./four 59 <base >candidates
./target2 59 candidates 1044 6000000 6 3 <base
```

Use iteration 1229349 for 3 more words (switch.txt). The output records
the iteration number, number of additions, permuted positions
of the first 56 points, bitmasks of added words, number of
graphs changed, then pairs (zero-based graph index, new mask).
