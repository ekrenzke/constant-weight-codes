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

This uses the same 990-word core as my 55-8-6 but is not an extension
of its completed code. Add a fixed point. `out6.cc` computes compatible
sets on the old points, in lexicographic order, pruning by triples
already covered. As at length 55, separate out eleven components each
of all 6-subsets of a 10-set (those sets where every triple occurs in
35 compatible sextuples). They contribute 22 words by greedy packing.

There are 1155 other compatible sextuples. To these add the 3465
compatible 5-sets outside the eleven components, each extended with
the new point. Build a graph on the candidates by joining pairs that
share a triple. Using tabu search in degree buckets, seed 42, `mu2.cc`
finds 156 independent vertices: it exchanges a high-conflict vertex for
a low-conflict one, briefly forbids reversing moves, and occasionally
perturbs the search by releasing conflict-free vertices. First I tried
using all the length-55 extras and found too few compatible 5-sets;
searching for both sizes together was key.

To gain one more I used the filter from length 55. The 1155 sextuples
are all the 6-subsets inside 165 groups of size seven. Count triples
shared by different groups: each sextuple contains three or four, and
retaining just those containing three helps avoid conflicts. I retained
all the extended 5-sets (trying just the ones with a single shared
triple didn't work), and switched to `mu4.cc`, which periodically
resets to the best solution so far. The solution uses 78 more ordinary
sextuples and 79 extended 5-sets, for 990 + 22 + 157 = 1169.

Finally I tried keeping exactly one choice per 7-group: either one of
the 28 sextuples from extending the group by the new point, or a blank.
`walk.cc` starts with seven blanks and moves either by changing a
conflicting choice in its own group or by making a high-conflict group
blank and filling some other blank. Again use tabu, minimizing the new
number of conflicts and breaking ties uniformly. Every 20000 steps or
so, sometimes reset to a random best-scoring state seen. Unfiltered
choices (mode 6: allow four shared triples, or two for an extended
5-set) with tabu tenure 2..15 gave a hit after 4307319 steps. This
solution has 76 ordinary and 82 extended for 990 + 22 + 158 = 1170.
`make` repeats the construction from the core representatives including
the last tabu search and verifies the packing.
