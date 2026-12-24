Use eight groups of seven labels, one group per element of GF(7) plus
infinity. A cubic graph contains a polynomial's values in the finite
groups and the cubic coefficient at infinity. Distinct degree ≤3
polynomials agree at most three times counting infinity: equal leading
coefficients drop the degree of the difference.

Delete these (group, label) points: (0,0), (4,4), (5,4), (6,0).
For the extras, these are the actual points removed. For the cubic
part, instead delete one position in each of groups 0,1,2,4,
groups indexed 0–6 then infinity. The deleted labels correspond to
the fourth powers of the finite indices.
With just four deletions this attains the four-term inclusion-exclusion upper bound.
Subtract these values groupwise (so the deleted labels are now 0).
Then exchange groups 3 and 4 so the first four groups are the short ones.
The change from deleting in 0,1,2,3 to 0,1,2,4 tests a different orbit
of four-subsets under the projective linear group on the eight groups.
It affects how well the later additions work.
Keep all 1296 avoiding cubic graphs (by enumerating the 2401 polynomials).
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
309 extras using swaps. Arguments: deletion bitmask (bit 7g+i means
label i in group g), RNG seed, then one argument per round of the
form `conflict_cap:steps:stall_limit:inverse_kick_rate`. Each round
enumerates three-group words having at most the stated number of
conflicts, accelerated by pricing two-group restrictions and correcting
for words on the same triple. Build the conflict graph of that pool
and the current solution. Add free vertices, then randomly swap in a
vertex with one conflict (occasionally two or three), remembering the
best solution and reverting to it when stalled. Use the best in the
next round. Increasing caps 1,2,2, then six at 3 and four at 4, avoid huge first-round pools.
This makes 1605 words (improving the table), independently of the
alignment of the two parts, as long as groups are mapped to groups.

Now align the cubic part to the extras so we can insert words
supported on FOUR groups. This idea arose at length 48 when even
checking for trades out to five words failed to break a tie. In my
first search I got two additions on an earlier set of 308 extras
by using short trades among the extras, but even short trades could
not get any four-group words on the new set of 309. Instead I put
the four-group words **into** the last swap pool and checked for a
compatible labeling only on reaching the desired number of words.

Restrict to sizes 3,1,1 on three full groups and 3 on one short group
(a pattern observed by enumerating four-group words compatible with
the 1296 cubic graphs). This gives 96 possibilities on the graph
side. On the extras side, I found 171 such words with at most one
conflict each with the 309. Use all 171, along with the 309 and
3-group words having at most four conflicts each. Run the usual
swaps on this graph, seeded again with 1, with two differences:

* Only 3000 steps (reverting to the 309 every 501 steps), with a
  1/40 kick rate. Check for solutions at 312 and above.
* Add edges between any two four-group words that cannot be mapped
  to two of the 96 possibilities by a common relabeling (matching
  groups of equal size, and permuting inside groups). To test this,
  hash ordered pairs by their eight groups' signatures sorted in
  ascending order. The signature in a group consists of the short
  group flag and sizes in that group of both sets and their
  intersection. Without these edges, runs reached large numbers of
  extras but a compatible relabeling was highly unlikely.

On reaching the target, try all ways of matching the first two
four-group words to two possibilities for the 1296, and enumerate
the permutations matching the groups accordingly. Try extending to
all four-group words by backtracking. Maintain corresponding
partitions of the two point sets, initially the groups. Each new
match cuts each part into two (inside and outside); require the
corresponding part sizes still to match. At the end, any bijection
of corresponding parts will work. This led to 308 extras on three
groups and four on four groups, for 1608 total. No shortening from
another landed result.
