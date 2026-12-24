# A(33,10,6) ≤ 31

Assume 32 blocks of size 6 on 33 points, no two blocks meeting in more
than one point. The key is to work **dually**, starting from two points
rather than two blocks. The blocks through each will give coordinates,
and because all blocks (but not all points) have size six, enough of the
remaining blocks must give full permutations. The obstruction is a small
clique computation with symmetry and coloring, entirely in Lean's kernel.

## Forced grid

Each point has degree at most six; its deficit d from six leaves 2+5d
other points not joined to it by a block. Total deficit is six, hence at
least 27 points of degree six. Among these are two unjoined points x,y:
otherwise ≥54 missing-pair ends there would require as many at the other
points, where there are at most 42. Let a be the other point not joined
to x, and b the other point not joined to y.

Make a 6 by 6 grid with the blocks on x as rows and those on y as
columns. All points except x,y,a,b are now cells, with no collision.
Every row and column misses at least one cell. Of the 20 blocks outside
the grid axes, retain those avoiding b. If a=b we have at least 14
blocks left, all full permutations in the grid with a matching removed.

If a≠b, b already lies on one axis block so we retain at least 15
blocks. Of these at most five use a, leaving at least ten full
permutations. Each block on a gives a partial permutation of length five
avoiding the column j through a. The partials are disjoint (they already
meet at a); any other pair agrees at most once. Of the seven missing
cells, two must be in column j and two in some row i. Up to relabeling
there are just two patterns according to whether (i,j) is missing:
a matching plus an edge, or two disjoint two-edge stars and three
independent edges.

## Search

For each of the latter patterns, enumerate full permutations (212 or
214) and partials (309 or 298). Put the **least** full-permutation index
as low as possible under coordinate relabeling preserving this pattern.
Thus if a full permutation occurs, no transform of it has lower index
than this minimum. `BitsDual33` checks this reduction using explicit
symmetries. Completeness of the bit tables and every intersection test
are proved, not assumed.

For a fixed first full permutation, intersect compatibility masks on
selection. With n more vertices needed, at least n−5 must be full.
Greedily remove n−6 independent sets from the full candidate mask:
the remaining mask must still hit every possible solution. Branch on
one of its elements: either delete or select. A selection starts a fresh
coloring from **all** compatible full candidates still available (not just
the uncolored ones). When n≤5, skip coloring and branch on all full
candidates, checking the partials when no full candidates remain.
The search conservatively treats n=1 as possible even with no candidates,
and likewise treats exhausted recursion fuel as possible. `DualSound33`
proves the pruning invariant; `DualCheck33_*` evaluate the searches,
split at the choice of second full permutation, and `DualCover33` covers
all such choices. No instance survives.

When a=b we may rename the missing matching to the diagonal. Select 14
of the full derangements. Their 84 incidences on 30 cells have at least
156 ordered contacts: if m is a cell multiplicity then m(m−1)≥4m−6.
Thus some derangement
meets at least 12 others. `Six33` only needs 11. By conjugation there
are four types for the distinguished derangement (cycle lengths 6, 4+2,
3+3 or 2+2+2). For each type `Hunt33` searches for an 11-clique in its
meeting neighborhood plus at least one further compatible derangement,
again by greedy independent sets and branch and bound. There are none.

## Replay

With Mathlib and Lean as for `bounds/lean/CWBounds.lean`, compile the
following modules in `bounds/lean` in this order, using for example
`lean -j1 -s65536 -o MODULE.olean MODULE.lean` with that directory on
LEAN_PATH. Serial builds recommended for memory. Then run Lean on
`solution.lean` here. The axiom check is included.

```
CWBounds Base33 Stats33 Reduce33
Dual33 Rename33 NormDual33 MakeDual33
DualBits33 DualLead33 DualMasks33 Seek33 BitsDual33
Search33 Hunt33 HuntTest33_1 ... HuntTest33_4 Six33
DualSearch33 DualSound33 DualCheck33_1 ... DualCheck33_25 DualCover33
```

The direct approach starting from two **blocks** also led to permutation
cliques in the disjoint case, but the case of two intersecting blocks
required a more expensive multi-group search. Starting from two unjoined
points avoids that problem completely.
