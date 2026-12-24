# A(26,6,10) >= 9264

`win26` gives n, w, label, two permutation generators (A=bit 0
through Z=bit 25), `.`, size, then 30 orbit representatives as
bitmasks. `make` develops these orbits. The group has order 504,
center of order 3, and point orbits of sizes 24, 1, 1.

I found the group by sampling pairs of permutations in small
symmetric groups, keeping moderate group orders, then trying coset
actions and ranking by the expected number of group elements
sending a uniform weight-w word to distance 2 or 4. This can be
estimated exactly from cycle types by counting binary strings with
a prescribed number of runs on cycles. Low counts can help preserve
large orbits. The coset action, not the original generators sampled,
is what matters here: use the two generators recorded in `win26`.

`extend.cpp` is my search program. Compile with g++ -std=c++17 -O3;
run with arguments `19000000 7124 9131 400`, feeding the part of
`win26` before `.`. The last solution printed is the one here
(reached after about 260k iterations). Enumerate internally compatible
orbits and build their compatibility graph (2358 vertices) by testing
all distance-2 and distance-4 neighbors of one representative against
an orbit index. Thus every clique yields a code, with orbit sizes as
vertex weights. A step removes up to six orbits and tries up to eight
randomized refills, accepting losses stochastically with cooling and
restarting on stagnation.

I had first obtained 9125 from an affine group of order 600 fixing
the last point, the group from 25-6-9 but a fresh search. Neither
bounded clique search nor small trades helped much. Longer runs on
the order-504 group, which initially gave 8816, reached 9131 and then
this improvement with a change of seed.
