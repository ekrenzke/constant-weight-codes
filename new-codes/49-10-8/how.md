Use eight groups of seven labels, one group per element of GF(7) plus
infinity. A cubic graph contains a polynomial's values in the finite
groups and the cubic coefficient at infinity. Distinct degree ≤3
polynomials agree at most three times counting infinity: equal leading
coefficients drop the degree of the difference.

Delete these (group, label) points: (0,0), (2,2), (3,5), (4,1), (5,1), (6,3), (7,4).
For the extras, these are the actual points removed. For the cubic
part, instead delete one position in each of the first 7 groups,
groups indexed 0–6 then infinity. The deleted labels correspond to
the fourth powers of the finite indices.
No cubic matches five fourth powers, so this attains the four-term inclusion-exclusion upper bound.
Subtract these values groupwise (so the deleted labels are now 0).
Keep all 819 avoiding cubic graphs (by enumerating the 2401 polynomials).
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

`search.cpp` reads the eight starter masks, shortens, and rebuilds to
233 extras using swaps. Arguments: deletion bitmask (bit 7g+i means
label i in group g), RNG seed, then one argument per round of the
form `conflict_cap:steps:stall_limit:inverse_kick_rate`. Each round
enumerates three-group words having at most the stated number of
conflicts, accelerated by pricing two-group restrictions and correcting
for words on the same triple. Build the conflict graph of that pool
and the current solution. Add free vertices, then randomly swap in a
vertex with one conflict (occasionally two or three), remembering the
best solution and reverting to it when stalled. Use the best in the
next round. Increasing caps 0,1,2,2, then six at 3 and four at 4, avoid huge first-round pools.
The last two cap-4 rounds with shorter restarts are inspired by
0d01e84’s improvement on 54. This makes 1052 words (improving the table), independently of the
alignment of the two parts, as long as groups are mapped to groups.

Now align the cubic part to the extras so we can insert words
supported on FOUR groups. This idea arose at length 48 when even
checking for trades out to five words failed to break a tie. First
enumerate all possible single additions on four groups on each side
separately (allowing swaps as below; `collect.cpp`, recursive with masks of forbidden points
per triple). For a permutation between the groups (only matching
groups of equal remaining size), list the pairs of additions with
matching per-group counts. Find a large compatible subset of pairs
by depth-first search (`align.cpp`). Three constraints apply:

- The selected additions must themselves meet pairwise in ≤3 points.
- There must be a common relabeling within each group identifying
  the additions across all pairs. Maintain corresponding partitions
  of the two point sets, initially the groups. Every new pair cuts
  each part into two (inside and outside); require the corresponding
  part sizes still to match. This can be tested as a lookahead:
  whenever a part splits, check if each remaining pair has equal
  counts in the newly split-off part. At the end, any bijection of
  corresponding parts will work.

- Permit neutral trades among the extras before adding the new words.
  Enumerate 3-group words not present that have ≤2 conflicts with the
  233. Collect trades replacing one or two of the 233 with as many
  mutually compatible candidates, requiring a connected bipartite
  conflict graph of removed vs inserted words. The four-group search
  treats only extras not in any trade as fixed. For one addition, or
  for a whole proposed set of additions, check whether the extras
  that conflict can all be removed by disjoint trades. This is another
  depth-first search; at each step pick an extra still needing removal
  and test all trades containing it and compatible with the additions
  and any trades previously selected.

In this way I got 7 additions for 1059 total. No shortening from
another landed result. `relabel.txt` has the number of additions,
then 56 zero-based images (cubic points to extra points, deleted
points ignored), then the addition masks in the extras' labeling,
then old/new mask pairs for one swap.
`make` reruns the orbit development and swap search, then uses that
alignment. To rerun the final alignment search in a scratch copy:

```
mv relabel.txt saved
./make >extras
g++ -O3 -std=c++17 collect.cpp -o collect
g++ -O3 -std=c++17 align.cpp -o align
./collect 9042452950351873 2 <extras >candidates
./align 9042452950351873 4432676798593 5000 7 5 <candidates | tail -1 >relabel.txt
```

The alignment search limits are 5000 group permutations and stopping
upon reaching seven additions (starting with five to beat). The two integer masks before the limits
are the sets of deleted points for the two parts.
