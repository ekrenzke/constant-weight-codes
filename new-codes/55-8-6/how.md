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

`make` develops this core then runs the rest of the search. `out6.cc`
lists in lexicographic order all compatible sextuples by pruning with
the triples already used. Pairwise conflict (at least three common points)
splits these into eleven components each consisting of all 6-subsets of
a 10-set (recognized by all their triples appearing 35 times), plus a
1155-vertex graph. Of the triples used by those 1155 vertices,
330 occur 12 times each and 4785 occur four times each. Thus if we
want to pack many vertices it pays to use the frequency-12 triples
sparingly. Each vertex uses three or four of these; I tried keeping
only the 660 that use three. This gave one extra word compared to
searching all 1155.

Each star contributes two words by greedy packing. From the
remaining candidates `mu4.cc` selects 107 by tabu search (seed 42).
Exchange a high-conflict vertex for a low-conflict one, sometimes
disrupting by removing vertices of degree zero, temporarily forbidding
reversal, and using degree buckets for fast updates. I also periodically
reset to the best solution so far. `make` repeats the construction,
including the tabu search, and checks the 1119 words.
