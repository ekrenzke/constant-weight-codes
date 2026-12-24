Use eight rows of eight points each. As in `start/62-10-8`, first take
the 4096 graphs of polynomials of degree at most three over GF(8).
Different graphs meet at most three times. Any eight points on at most
three rows also meet each graph in at most three points. This reduces
the problem to finding more than 848 such extras meeting each other in
at most three points.

**Structured search.** I tried regular groups of order 64, with the rows
being the left cosets of an order-eight subgroup H. I generated group
tables by successive index-two extensions (kernel action and square of
a coset representative), keeping representatives by fingerprints, and
looked at automorphisms preserving H. I included order-three or order-two
automorphisms to reduce the number of orbits. For involutions I sampled
orbits with row sizes 3,3,2 and ranked actions by estimated orbit count
times the cube of the probability two orbits are compatible. This is
motivated by the expected number of seven-cliques under independent
edges, since seven orbits of size 128 would suffice. I searched some
high scoring actions more thoroughly including patterns 4,2,2; 4,3,1;
4,4. I did not find seven full orbits.

The winning action is specified in `group()` by four permutations in
algebraic normal form; the first three generate the regular subgroup,
the fourth is an involution normalizing it. Build `search.cpp` with
`g++ -std=c++17 -O3 -march=native` and run with any argument to redo the
orbit search on this group. `reg.h` develops words by the regular group,
`aut.h` merges orbits using the involution; internally conflicting orbits
are discarded. `clique.h` tests compatibility using shared orbits of
4-subsets, and searches for weighted cliques by repeated bitset
intersection. To cut repetition it uses as first vertex a representative
under the commuting automorphisms preserving H. The best fully invariant
result I obtained here had 840 extras. Two cliques reached 832 using
six full orbits plus a size-64 orbit.

**Breaking symmetry.** Keep just the six full orbits from the first such
832 and drop the short orbit. Enumerate the 704 compatible words using
row-pair lookup tables followed by checks on triples (`extras.h`). Greedy
insertion followed by randomized swaps gives a further **96** words,
not just 64: refill to maximal, exchange a small number of conflicts for
an unselected word, repeat with occasional restarts at a best solution
(`mis.h`). The other six-orbit seed had many more candidates but I only
found 88 additions there. This strategy was inspired by d5a5a94's and my
related searches at smaller lengths. `make` uses the six representatives
and repeats the swap search deterministically. No shortening used here.
