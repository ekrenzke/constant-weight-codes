Use the same affine group as in 27-6-10, fixing the new point (see
`base` for the generators; A=bit zero through ASCII 92=bit 27).
Orbits of ten-sets split into two kinds according as they contain
the new point or not; i.e., nine-sets or ten-sets on 27 points.

Multistart orbit packing with randomized removal and refill (`many.cpp`)
worked well on 27 points, but directly on 28 I only got 18993. Another
try keeping subsets of good solutions and completing with a budgeted
clique solver (`subsolve.cpp`) reached 19110. Instead I started from a
pool of strong solutions to the 27-point ten-set problem extracted from
all these searches. Keeping a pool of solutions with weight at least
35*351, generate mutations by dropping orbits and forcing in a new
one, then completing with limited DFS. Whenever the solution is new
and still above threshold, add to pool and run a weighted clique
solver to pick orbits of nine-sets compatible with these ten-sets.
Use descending weight and then descending compatibility count as the
input order, greedy coloring to bound recursively. Ignore orbits
smaller than 351 throughout, except to greedily add them at the end.

Compile `elite.cpp` with g++ -std=c++17 -O3, run ./a.out 0 35 3500
1500000 <src28 (serialized initial seeds). The 19344 line used for
`base` appeared early. `make` just expands these orbits.
