The initial 4234 came by one-point lift of the earlier 3966 at length
39. Now use the 4088-word core from `found/39-6-6` instead (the orbit
part before the three last additions). The file `seed` concatenates
`o739` and `orbits` from that directory.

`tr.cpp` lists free extensions (words using the new point and compatible
with all core words), and runs tabu search for a large compatible set.
This adds 147 words. Then allow trades removing one old word to add
two or three extensions which conflict with just that old word.
Filter by cost against the free solution and run weighted tabu search
including these trades, with each move weighted by its net gain. This
brings the gain to 184. `make` replays this search (g++, libstdc++).

**Further asymmetric search: 4272 → 4318.** After the lift, use
`upd3.cpp` for 25 epochs. At the beginning of each epoch enumerate
all 6-sets, retaining the current solution and any other set clashing
with at most three solution words. Index the 4-subsets to find clashes.
On this induced conflict graph run tabu search, usually swapping in a
vertex with just one clash, occasionally accepting losses, greedily
refilling any free places. Restart periodically or when more than four
below best. Randomly adopt ties to allow movement across plateaux. The
best at the end of the epoch seeds the next epoch, so the candidate pool
changes over time. The final code need not preserve the core symmetry.
