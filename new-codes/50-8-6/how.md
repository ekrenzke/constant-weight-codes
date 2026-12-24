For 50=2·5² points use two copies of F₅². Act on both in parallel by
translations and the order-12 matrix with columns (0,1), (1,2). Take
the six orbits specified in `make`. No triple is repeated, so the
minimum distance is at least 8. The executable also checks this.

I searched by viewing packings as weighted cliques on admissible
sextuple orbits: I reject an orbit if a triple would occur twice in it,
and forbid two orbits using the same triple orbit. I use a bitset DFS
ordered first by decreasing orbit size, then with randomized tie breaks.
`g++ -O3 -std=c++17 orb.cc && ./a.out < search50.in` searches this
case. Input is n, record, seconds, seed, number of generators, then
zero-indexed permutations. The last field of output is the list of
representative sextuples as bit masks.

I tried cyclic groups, multipliers, and a range of direct and semidirect
products. To look beyond cyclic shifts, I enumerated companion matrices
on vector spaces for the linear part, also allowing extra cyclic layers.
The 50 search improved when I **removed** the layer swap, allowing two
different packings inside the planes. No one-point extension simply by
appending a word is possible here: no five-set avoids covered triples.
