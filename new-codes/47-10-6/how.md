### 65 blocks on 47 points

Use the semidihedral group C8 ⋊ C2 (the involutory automorphism of C8
is multiplication by 3). Let the group act on two copies of itself and
on four coset spaces of degrees 8, 4, 2, 1. Take seven orbits of blocks,
of sizes 1, 4, 4, 8, 16, 16, 16. The actual subgroup masks and starters
are in `make`; see the multiplication there for the numbering. Pair
coverage is at most one, hence distance at least ten.

I first tried cyclic automorphisms without success. I obtained 64 with
a refinement of the coset space search for `../61-10-6/`. I later
found the 65-block code (essentially just putting in a block formed
from the orbits of sizes 4 and 2) using:

```
g++ -O3 -std=c++17 both.cpp -o both
python3 group.py 16 | grep '^M8x2r3k0 ' > groups
./both 90000000 groups 3000000 2000 6 2 47
```

Arguments are lift budget, group file, projection node limit and
profile limit per action, maximum point orbits, minimum regular
orbits, and lengths to try. The successful profile alone is in
`profile`.

Rather than filtering precomputed profiles generated with aggregate
constraints, `both` fixes the group action before searching for
feasible projections. First make a list of possible single block
profiles respecting the actual group action. For each, besides costing
incidences in each point orbit and pairs between each two, take
the minimum occupancy of each class of pair orbits (specified by
point orbits and size). Also check an upper bound on incidence with
each earlier block orbit. This pruning lets me search more relevant
profiles.

I have also added symmetry breaking to `general` from the 61-point
search. Each point orbit G/H admits independent right translations
by the normalizer of H. When a block first uses this orbit, its
first point there can be taken least possible under these translations.
Also, for a block stabilized by T, in one orbit already used before
this block, the least point can be minimized by applying an element
of the normalizer of T (on the left) to the whole block. All these
choices refer to a preliminary order of the block orbits, favoring
those with fewest candidates; once candidates are generated the search
can still change variable order dynamically. As before, heuristics
and budget limits are used and no exclusions are claimed.
