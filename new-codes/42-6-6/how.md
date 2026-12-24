The first three generators are left multiplication in a group of order
42 (affine group of the line over GF(7)). The last two generate a
subgroup of order 21 of the automorphism group. This yielded 140
orbits on 4-sets and 1478 valid orbits on 6-sets, with 5194 words in
nine orbits chosen. My other choice of automorphism subgroup (order
42) on the same regular group had only 72 vertices and gave 5047.
Finally I tried greedily fitting additional words amongst the 189
available, yielding 27 more; `make` does this by scanning all 6-sets.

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
This search completed for this group.

```
g++ -O3 -std=c++17 fcl.cpp -o cl
./cl <group.in
```

Input header: label, old record, node limit, seed, n, #generators; then
generators as zero-based permutations. Output ends in representative
bit masks (point 0 low), which `make` closes under these generators.
