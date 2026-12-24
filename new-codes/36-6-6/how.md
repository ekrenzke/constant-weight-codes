The first four generators given in group.in generate a regular
subgroup of order 36; the remaining three generate a subgroup of
order 8 fixing zero and normalizing it. There are 224 orbits on
4-sets, and 2086 valid orbits on 6-sets. I selected 13 of the latter.
A shorter run of 100k nodes got just 2448; extending with reversed
weight order gave 2568, also short of the record. But with the
original ordering a deeper search gave 2760. Adding a point to
this code and running an independent set heuristic to fill in words
using that point reached only 3072, not enough at n=37.

I searched groups having a regular normal subgroup: take a small
solvable group acting by left multiplication, and adjoin generators
of a subgroup of its automorphism group. This was motivated by
success with affine groups, the special case where translations
form an elementary abelian group. I generated sample groups by
successive cyclic extensions, finding automorphisms by images of
generators, trying especially groups whose order is near C(n,4)/150
to keep the search space feasible without too many conflicts.

For a given group I enumerated the orbits of 4-subsets. At an orbit
representative, try adding each pair to obtain a representative of a
6-set orbit. Require that stabilizers and transports at this orbit
of 4-subsets are consistent (no repeated 4-subset), then count the
multiplicities with which this orbit of 6-sets uses the other orbits
of 4-sets, by orbit sizes. On internally valid orbits of 6-sets do
maximum weight clique search (compatibility = disjoint sets of
4-subset orbits; weight = size) by DFS in descending weight order.
Search truncated at 420M nodes.

```
g++ -O3 -std=c++17 fcl.cpp -o cl
./cl <group.in
```

Input header: label, old record, node limit, seed, n, #generators; then
generators as zero-based permutations. Output ends in representative
bit masks (point 0 low), which `make` closes under these generators.
