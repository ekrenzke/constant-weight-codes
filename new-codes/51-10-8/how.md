Use eight groups of seven labels, one group per element of GF(7) plus
infinity. A cubic graph contains a polynomial's values in the finite
groups and the cubic coefficient at infinity. Distinct degree ≤3
polynomials agree at most three times counting infinity: equal leading
coefficients drop the degree of the difference.

Delete these (group, label) points: (0,0), (2,6), (3,2), (4,2), (7,2).
For the extras, these are the actual points removed. For the cubic
part, instead delete one position in each of the first 5 groups,
groups indexed 0–6 then infinity. The deleted labels correspond to
the fourth powers of the finite indices.
No cubic matches five fourth powers, so this attains the four-term inclusion-exclusion upper bound.
Subtract these values groupwise (so the deleted labels are now 0).
Finally exchange cubic groups 3 and 4 (both have a deletion).
Keep all 1111 avoiding cubic graphs (by enumerating the 2401 polynomials).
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
279 extras using swaps. Arguments: deletion bitmask (bit 7g+i means
label i in group g), RNG seed, then one argument per round of the
form `conflict_cap:steps:stall_limit:inverse_kick_rate`. Each round
enumerates three-group words having at most the stated number of
conflicts, accelerated by pricing two-group restrictions and correcting
for words on the same triple. Build the conflict graph of that pool
and the current solution. Add free vertices, then randomly swap in a
vertex with one conflict (occasionally two or three), remembering the
best solution and reverting to it when stalled. Use the best in the
next round. Increasing caps 1,2,2, then six at 3 and four at 4, avoid huge first-round pools.
This makes 1390 words (improving the table), independently of the
alignment of the two parts, as long as groups are mapped to groups.

Before aligning I then obtained one more extra by varying the swap
procedure (class `M`, RNG reset to seed 0). Try to avoid reinserting
very recently removed words, and occasionally let a tie replace the
best packing. In addition to direct gains, check for improvements
from ties by examining the connected components of the symmetric
difference (edges = conflicts). Any component with a net gain can
be taken on its own, even if another would cost as much.
Here one such component replaced 30 extras by 31; this gave 280.

Now align the cubic part to the extras so we can insert words
supported on FOUR groups. This idea arose at length 48 when even
checking for trades out to five words failed to break a tie. First
enumerate candidates for single additions on four groups on each side
separately (`collect.cpp`, recursive with masks of forbidden points
per triple). For a permutation between the groups (only matching
groups of equal remaining size), list the pairs of additions with
matching per-group counts. Find a large compatible subset of pairs
by depth-first search (`align.cpp`). Two constraints apply:

- The selected additions must themselves meet pairwise in ≤3 points.
- There must be a common relabeling within each group identifying
  the additions across all pairs. Maintain corresponding partitions
  of the two point sets, initially the groups. Every new pair cuts
  each part into two (inside and outside); require the corresponding
  part sizes still to match.  At the end, any bijection of
  corresponding parts will work.

Also harvest neutral trades, by running additional swaps on the
triple-group extras in `collect.cpp`. At ties with the original
packing, take connected components of the symmetric difference
(edges = conflicts), keeping those with as many insertions as
removals. Mark all extras touched in such trades as flexible.
Ignore flexible extras when generating four-group candidates. But
in the alignment search require the chosen set to be compatible with
the extras after some subset of trades. To test feasibility branch
on a conflicting extra and try removing it by each compatible trade.
This gave 4042 possible trades. A shorter harvest using swaps
with up to 3 conflicts instead of 4 found just 137 trades and
did not give as many additions.

I got 5 additions on top of 280 extras and 1111 cubics, for 1396 in
all. Not shortened from another landed result. `relabel.txt` has
the number of additions, then 56 zero-based images (cubic points
to extra points, deleted points ignored), then the addition masks
in the extras' labeling, then pairs of masks (extra removed,
replacement). `make` reruns the orbit development and swap search,
then uses that alignment. To rerun the alignment search in a
scratch copy:

```
mv relabel.txt saved
./make >extras
g++ -O3 -march=native -std=c++17 collect.cpp -o collect
g++ -O3 -march=native -std=c++17 align.cpp -o align
./collect 2251800896864257 <extras >candidates
python3 sym.py
./align 2251800896864257 270549121 500 5 4 sy51 <candidates | tail -1 >relabel.txt
```

The arguments are deletion masks for extras and cubics, group
permutation limit, target, starting best, and a list of permutations
to use as symmetry reductions on the cubic side (generated by
`sym.py` from fractional linear maps preserving the deleted groups).
These reductions are only a search heuristic; no claim of exhaustive
coverage is needed.
