## A(38,4,5) ≥ 14023

Keep infinity fixed and act on the other 37 points by x ↦ ax+b
mod 37. Start with 14 full affine orbits (13431 words), whose representatives
are in `make`. Every quartet in one of these words occurs just once.
Add **16·37** images of {0,3,5,9,14}, using every translation but only
16 carefully chosen multipliers a. None of the quartets in these new words
are in the first 13431 words (by affine symmetry one only needs to test the
base against the original code).

For the added words, the nonidentity affine maps taking this base to a
neighbor sharing a quartet are exactly (a,b) = (7,16), (13,3), (16,3),
(20,14), (36,14); one can simply loop through all 1332 maps. In discrete
logs to base 2 mod 37 the corresponding exponents of a are ±4, ±11 and
18 mod 36. The selected exponents are

    {20,13,34,27} + {0,8,16,24}  (mod 36).

Their differences avoid all five forbidden values. Thus applying all
translations with these multipliers is safe. In fact avoiding just ±4
already means selecting at most four exponents per residue class mod 4
(independent sets of 9-cycles), so we can't gain any more by selecting
translation orbits within this one affine orbit.

### Search

Motivated by `start/38-4-5/how.md` I repeated the large-group to small-group
refinement approach with a new orbit search, focusing on pure translations
in the second stage. `./search` compiles `orb.cpp`, enumerates full affine
solutions of size at least 12600 and takes the 21 best (size 13431), then
tries deleting each single orbit and packing the remaining holes by
translation orbits. The winning solution actually keeps *all* the original
words. The corresponding search keeping also multipliers of order three
only matched 13875. Removing two orbits didn't do better here either.

Implementation: index orbits by combinatorial ranks. A word orbit is valid
iff five times its size equals the sum of the sizes of the distinct
quartet orbits it meets. Branch on an uncovered quartet orbit with fewest
positive remaining options, allowing skips and pruning by total weight of
coverable orbits. The first stage outputs each solution as size then one
bitmask per orbit. The second reads these and outputs successive improvements
in the same format, with bitmasks now representing translation orbits;
there's a cutoff of 50000 search nodes per deletion. The last line gives
the 379 translation orbit representatives. `./make` only needs the resulting
short affine description, not the search.
