Take the affine plane of order 7 and three extra points. Having
only reached 12544 with affine maps of the field of 49 elements, I
looked for solvable subgroups of GL(2,7), extending by prime factors
one at a time, and tried various coset actions on extra points. The
successful group has order 2352. Its generators are in group.in:
the first two translate, the remaining five fix the origin and generate
a linear group of order 48 acting also on the extra three points.

For each orbit of 4-sets, extend a representative by all pairs. Keep
only 6-sets producing internally compatible orbits (check that the
added pair is stabilized by the stabilizer of the representative;
for each 4-subset of this 6-set equivalent to the representative,
check transport back gives the same extension; use multiplicities
and orbit sizes to check the other 4-subsets). Keep the orbit only
when the representative belongs to the earliest 4-set orbit used.
Then by DFS find a maximum weight clique in the graph on the 715
retained orbits with edges for disjoint lists of 4-set orbits and
weights equal to 6-set orbit sizes. This search completed in 455100
nodes, yielding nine orbits with total size 12740.

```
g++ -O3 -std=c++17 fcl.cpp -o cl
./cl <group.in
```

The group.in header is label, old record, node limit, seed, length,
generator count. Output ends with the nine orbit representatives
(decimal masks with first point low) which `make` uses to generate
the code.

To improve again, I noticed while examining addable words that every
line in the affine plane is free (no four on any line occur together
in any word). `make` takes six points per line for 56 more words. Then
it searches greedily through triples from the plane, in increasing
order of bit mask, adding them with all three extra points whenever
possible. This yields another 16 words, the maximum possible number
with all three extra points since the corresponding triples have to
be disjoint. Total 12812.
