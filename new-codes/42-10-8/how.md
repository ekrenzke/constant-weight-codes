A two-layer orbit search. Use two copies of Z/21. Act by simultaneous
translation by one, and a layer swap that doubles the label and **adds
one on the wrap**: (0,x) to (1,2x), (1,x) to (0,2x+1). This was one of
a sweep over two-layer actions with different multipliers, shifts on
wrapping, and tail permutations when length is odd or q < n/2.

In this case the group has order 126. The program `search.cpp` (C++17,
-O3, redirect input.txt to stdin) enumerates internally legal orbits
on 8-sets, via possible four highest bits of a maximum representative.
A packing disallows sharing a group orbit of 4-sets between starters.
A depth-first clique search, taking larger orbits first, found three
126-orbits, a 63-orbit and a 42-orbit, totaling 483. `make` regenerates
these five orbits. Earlier attempts using a cyclic translation group
with multipliers reached 462, no better, even allowing extra individual
words after forming a symmetric core.
