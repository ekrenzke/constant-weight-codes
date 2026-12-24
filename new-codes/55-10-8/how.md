Use eight groups of seven with the cubic graph construction over GF(7)
(including evaluation at infinity, i.e. the cubic coefficient). Distinct
cubics agree at most three times including infinity. Thus 2401 words on
56 points, all compatible with any word using at most three groups.

Search for 448 more words using triples of groups, invariant under
simultaneous cyclic shifts of group numbers and simultaneous cyclic
shifts of internal labels. These shifts need only preserve these 448,
not the cubic graphs. Compile `orbits.cpp` with g++ -O3 -std=c++17 and run
with `1 0 3 5000000 8` to sample cliques of eight compatible orbits of
type 3+3+2. Each number printed represents one block (bit 7i+j means
label j in group i), with the full orbit obtained by developing under
the 56 shifts. This uses an inverted index on 4-subset orbits to find
conflicts, then greedy insertion interrupted by random single deletions.
Sort the numbers in each line in decimal string order, deduplicate lines.

Shorten these ties of the 56-point bound by dropping label 0 in group 0.
The result has 2058 cubic graphs and 384 extras. Keep the graphs fixed
and improve the extras as in our 61–63 search: compute all words on at
most three groups with at most three conflicts among current extras;
make random swaps, refill to maximality, revert to the best after a
period without improvement, and after a round recompute candidates about
the best solution. This is `search.cpp`; arguments specify group action,
seed, conflict cutoff, restart interval, inverse kick rate, rounds and
steps per round. At first, I screened starts at 10000 steps per round and
retried promising ones at 100000; this gave 402 extras. Shortening alone,
or just greedy augmentation, wasn't enough.

For the improved version I used the larger pool from 56-10-8: sort the
deduplicated lines lexicographically, feed through `./near 1 0 3 4` to
exchange four orbits at a time, screen via `./filter 1 0 2` for many
single swaps (same commands as there, with orbits.cpp = gener.cpp).
21a3fb1 flagged my tie #16504 with five single-swap orbits as particularly
good after shortening at 53 and 54, and suggested the staged search.
The previous `make` ran from that tie with initial conflict limits 1,2,2,3,3,3
and seed 5 (tried 1..10). This breaks symmetry and gives **410 extras**.
Not derived by shortening a landed result.

### From 410 to 412 extras

After d5a5a94's starter and local search above, I used that same
starter but new software for the local search (`sw.cpp`, as at 54).
Filter to words of types 3+3+2 and 4+2+2 with at most a given number
of conflicts against the current solution, only counting conflicts
sharing at least two support groups. Build the exact conflict graph
on these and the current solution. Greedily add free words; else swap
in a random word with one conflict, occasionally two or three, rolling
back to the best after a stall. Start each stage from the best in the
last and use the same filter limits as above. Arguments: deletion
bitmask (bit 7g+i for group g label i), first and last RNG seed,
target extras. Tried seeds 1..2; the latter got 412. `make` then ran
that seed. Not a shortening of another landed result.

### 413 extras

Use the switched starter from the last improvement at 56 (change rep
2416771086 to 1342390339). Inspired by orbit anchors as at 64, I tried
fixing the same four orbits retained intact at 56 and searching around
them after deletion. Preliminary scores were a few words worse than
not fixing any. Retained the new extra stage at cap four, increased kick
rate and shortened stall interval. `param.cpp` takes the deletion mask,
a mask of fixed orbits (use 0), a flag to switch the starter (use 1),
first and last RNG seed, steps per stage, inverse kick rate, list of caps
as digits. Tried seeds 1..35 with 145000 steps per stage, kicks at 1/40,
caps 1223334. `make` now runs the best seed (5). Not a shortening of
another landed code.
