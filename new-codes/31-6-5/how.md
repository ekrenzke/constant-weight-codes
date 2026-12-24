I sampled affine groups on rows of prime-power order; this one has three
rows indexed by F3² and four extra points (see `group` for generators,
zero based). The first generator acts linearly on each row, interchanging
the last two rows. The second swaps the same rows as well as two extra
points. The last two generate simultaneous translation of the rows.

As in 35-6-5 and 56-6-5, `search` packs large orbits by bounded DFS,
checking whether a fractional relaxation on the remaining triple orbits
holds out hope of asymmetric completion. Take the third surviving core
(288 blocks); `harvest` drops all symmetry and walks on independent sets
of additional blocks, occasionally displacing more than one old block.
This reaches 374; restarting that search for longer didn't improve it.

`expand.py` develops the core and combines with the additions. A small
exact trade followed by tabu search in a fixed neighborhood improved to
378. Switching to a moving neighborhood improved further: `drift` runs
46 phases of swaps in which even the core can change. In each phase
restrict to blocks conflicting with up to k members of the current code,
starting k=1 and increasing to 3 or occasionally 4. After greedy additions,
make random one-for-one swaps with a preference for stale candidates,
occasionally displacing two or three blocks to escape local optima.
Restart with the largest code reached in the phase (including some ties).
The programs use fixed seeds and make reruns the winning profile only.
