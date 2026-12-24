Two layers of 17, the cyclic group of order 34 acting by simultaneous
translations and layer exchange. Six starters in make, bit i for coordinate
i (zero-based), generate one orbit of length 17 and five of length 34.

My own orbit packing search: compile search.cpp with g++ -O3 -std=c++17
-march=native and run with stdin from input. This gives the dimensions,
target, seed, generator and normalizer counts and the permutations (zero
based). Enumerate self-compatible orbits using maximal representatives
and their leading four bits. Assign to each the orbits of 4-sets used;
seek a disjoint collection by depth-first search with multiplier pruning
at the root. I prioritized short orbits here because the score to beat
was exactly one less than 11 times 17. Didn't get there with full orbits
first (time cutoff) or the two dihedral versions (negate within layers
when exchanging, or negate simultaneously without exchange).
