Fix one point. On the other 54 use the product of C2 with the
3-dimensional vector space over GF(3) acting regularly by translations
(first four generators) and a subgroup of order 39 of its automorphism
group (last two generators). This gave 179 orbits on 4-sets and 3027
valid orbits on 6-sets. I chose 14 of the latter. This improves my
previous 16191 (which started with a larger automorphism group but
needed a subgroup to refill); also beats 16497 with the group at n=54
fixing one point. Not obtained by extending the n=54 code.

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
Search truncated at 500M nodes.

```
g++ -O3 -std=c++17 fcl.cpp -o cl
./cl <group.in
```

Input header: label, old record, node limit, seed, n, #generators; then
generators as zero-based permutations. Output ends in representative
bit masks (point 0 low), which `make` closes under these generators.
