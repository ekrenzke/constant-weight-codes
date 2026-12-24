Start with my A(29,10,14) tie (1458) from clique search on affine
orbits on GF(27) with square multipliers. Like my Golay extensions,
use the extra point as a repair site: add 13 pure words, each having
just 14 blockers, all at distance 8. Favor sets with few distance-10
pairs among the blockers. For each of 148 affected old words move
one common bit to point 30. Solve by min-conflicts: in a distance-10
pair at least one must move a bit of the intersection. Direct orbit
extensions, random tens and a multiplier orbit didn't work.

Run f27.py; take the first 29 columns of grp27.13 (keep count line).
Feed to groupd 29 14 10 1458. Append first tie to that group input for
fixd 29 14 10 24. Feed tie then fixd output to mv29y (uses grp27.13).
