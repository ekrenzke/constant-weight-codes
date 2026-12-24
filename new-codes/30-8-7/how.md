I sampled coset actions, following the suggestion to look for groups
with few fixed points (inspired by 3ef8b53's work). The successful one
is a group of order 63
acting on 21+7+1. `group` is label, n, target, number of generators,
then generators as lists of images, zero-based.

To repeat the group search **for this action**, compile pax.cpp with
g++ -O3 -std=c++17 and run `./a.out 38000 <group`. It computes orbits
of quadruples and grows 7-sets from their least quadruple orbit. Keep
7-set orbits using any quadruple at most once, and pack by a bounded
weighted clique search, preferring large orbits, breaking ties by high
compatibility degree. This gets 374 words at length 29. `seed` gives
the final orbit representatives as integer masks; `develop` expands them.

Extending the 378 of 29-8-7 directly did worse. Instead, in finish.cpp,
append a zero to the original 374 and enumerate 6-sets avoiding every
quadruple they use. To these candidates append a one. Perform a seeded
random walk on packings of the candidates: fill greedily and randomly,
then kick in a new word with few conflicts. This gives 49 additional
words, hence 423. Extending by two and three points in stages fell short
of the next records.
