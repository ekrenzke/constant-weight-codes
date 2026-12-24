PSL(2,11) on 55 points gives a useful start. I got this action while
trying small-index subgroups as point stabilizers, up to conjugacy;
the points are cosets of an order-12 subgroup. I also tried shifts and
multipliers, multiple copies of smaller linear groups' actions, and
nonabelian regular groups extended by automorphisms. Full PSL symmetry
alone gave only 1045, so I tried completing a large partial solution
instead. `g++ -std=c++17 -O3 all55.cc && ./a.out < search55.in` prints
the large solutions found under the group (size >=990, then a summary).
Input is n, stopping threshold, seconds, seed, generator count, then
generators on coordinates numbered from 0. The program generates orbits
of sextuples avoiding repeated triples and searches sets of them having
disjoint triple orbits, trying heavier orbits first. Use the four orbits
on the first line, size 990 in total, given by representative bitmasks.

I use the same 990-word core as in my 55-8-6, not its completion.
Append three new points. I first tried the cyclic subgroup of order 11,
which gave 22 more orbits of 11, short by 5. Searching for small trades
and breaking the symmetry did not make up the difference. So I tried
smaller subgroups of PSL(2,11) with actions on the three new points,
including a cyclic group of order 6 acting by a 3-cycle. This worked.
`subgroup` records the generator (first three fields: name, order, number
of generators). `make` expands the four core orbits, plus 46 orbits
under this smaller group given in `orbits`. It checks the sizes and all
triple constraints.

Search details (compile C++17 with -O3): `out6 k`, with standard input
55 990 then the core masks, prints all k-subsets of the 55 points using
only triples left free by the core. Save as pa4, pa5 and pa6 for k=4,5,6.
`or55x 58 < subgroup` generates `s58.5.6`, the valid orbits on extending
those subsets with enough new points to reach size 6. This ignores
words containing all three new points. `echo s58.5.6 | w55 6` searches
for six CPU seconds by tabu: store unselected orbits in buckets by
weight minus the total weight they conflict with, then insert a high
gain one, evict conflicts and briefly mark them tabu. Occasionally
perturb, restart or restore the best. Variable tenures, random tie
breaking. The actual search had other groups in the same run so RNG
state and iteration count will differ; 247 was found within 2,014,975
iterations on this group. Each orbit is represented by a single mask
with bit i set for coordinate i (0-based).

Final improvement from 1237 to 1238: I used the method developed at
59-8-6 (but no codewords from that construction, except of course the
same core). The useful groups of old points are the same: 165 groups
of size 7 and 11 stars of size 10. To recover them, group the usable
6-sets on the old points by connectivity under single point changes,
then take unions. The cyclic solution above has 39 doubles (words
containing two new points), 13 for each pair of new points, the
maximum possible since the four old points must be disjoint for
words sharing both new points. Each double belongs to a different
group of seven. The 247 extra words also include four non-doubles per
star and one non-double in all but ONE of the 165 groups of seven.

I kept those doubles and asked for one non-double in each of the
165 groups and four in each star (preserving the counts by new point
within each star). This loses the symmetry but works. `make` replays
the choices from `repack` after expanding the original 1237-word
solution. The first two lines would give doubles removed and added,
both empty here. The remaining numbers are indices into the current
slot's legal choices, taking smallest domains first and not recording
indices for forced choices. `make` checks all triples again at the end.

`mkdir -p sat58; ./make --input | ex58 3000 8 0 100` exports the
CNF and variable map as sat58/a0.cnf and sat58/a0.map. The remaining
exports are not needed (they attempt changing the doubles too).
`order` simply recovers the search input ordering via indices into
sorted lists. Compile C++17 with -O3 -march=native. After propagating
forced slots and trying bounded backtracking, the CNF export demands
at least one choice from each slot, forbidding incompatible choices
between slots. I used CaDiCaL, defaults, in run-apart. Feed the masks
(second column in .map) for index zero and true variables to
`./make --encode` to get `repack`. If more than one choice is true in
a slot, just take one. Normal `./make` needs only Python 3.
