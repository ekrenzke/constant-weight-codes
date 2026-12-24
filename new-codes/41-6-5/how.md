### A(41,6,5) ≥ 970

Use the 40 points of PG(3,3) plus a fixed point. Sample subgroups by
pairing two random projective transformations with small orders. Keep one
per signature of orbit sizes and fixed point counts (`pg.cpp`, run in a
fresh directory, g++ -O3 -std=c++20 throughout). The successful pair is
in `make` (also the third group in `pg120`, with 40 appended to each
permutation). The points are enumerated as nonzero four-trit strings in
increasing numeric order, omitting a string if its negative already appeared.
With trits written least significant first, multiply row vectors on the
right by the following matrices (rows shown without spaces):

    1201    1221
    1110    0001
    1222    1022
    2212    1101

This group acts transitively on the 40 projective points.

Take six compatible orbits of 120 blocks apiece by bitset clique search.
Screen by fractional completion score: average over the group and solve
an LP on residual block orbits with triple capacities and rounded-down
pair capacities. This is a heuristic, not for proofs. `tight.cpp` with
arguments `6 120 949 400000000` reads the 41-point group as in `make`
(41 2 then two permutation rows) and gives 356 hits from 1038580 cores;
the successful core is #897779 with score 970. Tried other orders
including 96,108,144,160,192,216; shallow samples came up short.

Drop symmetry for the remaining blocks. There are only 2430 candidates
not conflicting with the core. As at 50-6-5, greedily saturate then add a
block conflicting in one or two triples, removing the conflicts, favoring
longer absent blocks. `make` repeats this from the six orbit starters
using `free16.cpp`; 250 additions already at iteration 111 with seed 1.

**Symmetry returns.** Though unconstrained, these last 250 blocks are
also invariant as a set under both generators! Here are their seven orbit
representatives, with orbit sizes at left (coordinates numbered 0–40):

    120   2 7  9 12 13
     10   0 4  5  6 40
     10   1 4  7 10 40
     40   3 4  9 11 40
     10   2 4  8 12 40
     30   3 8 15 16 40
     30   0 1  8 20 40

Thus the whole code consists of seven full orbits avoiding point 40 and
six shorter orbits through it. Point 40 occurs 130 times, meeting each of
the other 40 points 13 times. The 130 quadruples after removing point 40
form a 2-(40,4,1) design: repeated pairs would violate triple uniqueness,
and 130 × 6 = 780 exhausts all pairs.
