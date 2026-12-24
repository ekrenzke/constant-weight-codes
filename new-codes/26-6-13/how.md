# A(26,6,13) >= 16506

Label 24 positions by the nonzero vectors of F7² up to sign, choosing
the lexicographically smaller pair as representative (entries 0..6),
sorted. Add positions Y,Z. Act by GL(2,7) on vectors. For matrices
of nonsquare determinant only, keep Y and Z fixed and **complement
the entire word**. This works since w=13; the group on words has
order 1008. In `win26` the three generators are the matrices
(1 1;0 1), (0 1;-1 0), (3 0;0 1), on column vectors. The prefix `-`
indicates complement. A=bit 0, ..., Z=bit 25. After `.` are the size
and the representative bitmasks used by `make`.

Inspired by the success for 26-6-10 with an order-504 group having
center of size three on 24+2 positions, I tried the above vector
model, with various determinant restrictions and actions on the two
extra points. This is a fresh search, not a propagation.
This improves my earlier 16408 in which the nonsquare-determinant
matrices swapped the extra points, also freshly searched. Earlier
attempts had included an SL(2,11) action giving 16372 with individual
words added, and affine groups on 25+1 with complement operations.

My search is `extend.cpp`: compile with g++ -O3 -std=c++17, pass
arguments `84000000 5325 16408 250` and feed the portion of `win26`
before `.`. Enumerate the internally valid orbits (3616), tabulate
pairwise compatibility using each representative's neighbors out to
distance four, and optimize total size via repeated random removals
and greedy refills of cliques with simulated annealing and restarts.
The last solution output is the first beating the target (~4.8 million
iterations).

Finally, on this 16464-word base (`win26`), I ran `free.cpp` (same
compilation flags, `win26` on standard input). It checks which words
outside the pack remain compatible, by developing the base and testing
one word per orbit against it. Found 84 words with a conflict graph
of 42 independent edges. The orbit of one of the reported words
(30239200) gives all 84; least mask 17769807. Thus `make` can just add
from this orbit in increasing order, obtaining 42 extra words.
