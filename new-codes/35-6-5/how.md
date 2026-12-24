### An affine action on three rows, then change symmetry

I looked for a packing of triples by 5-subsets (distinct words may
share at most two positions) by first taking several whole orbits,
then optimizing the remainder without symmetry. The aim was to have
few triple classes to reason about without demanding that every last
block occur with the same symmetry.

Take three rows numbered 0,1,2, each indexed by Z/11, plus two extra
points. Use simultaneous translation by 1, simultaneous multiplication
by 6 with interchange of rows 0 and 2, and simultaneous negation with
interchange of the two extra points. The group has order 220. Coordinates
are 0 to 34 (rows in order, then extras); point i is bit i. Develop
`405102`, `1950`, `200403008` (hex masks), getting 220 + 110 + 110
blocks. To complete the packing, number the first and third rows A and C, the middle B.
Match A_i with C_i, and the two extra points with each other. For each
B_i add six blocks consisting of B_i and two matched pairs: the i pair
with the extra pair, and pairs i+j with i-j for j=1 to 5. Also add the
11 translates within B of the quadratic residues {1,3,4,5,9}.
Now there are 517 blocks.

The residual problem on the 24 non-B points is strikingly symmetric.
There are 1320 remaining possible blocks, permuted by the involution
swapping all 12 matched pairs internally. No such block has both
points of a matched pair. I tried several subgroups on the remaining
blocks; keeping just this natural involution proved effective. Search
for 44 disjoint *pairs* of blocks (no triple collisions) to add 88
blocks. `make` implements the search from this structure with fixed
random seed. It is self-contained Python 3.10+.

### How the initial orbits were found

I generated groups by randomizing layer and extra-point permutations
and unit multipliers. For a group, enumerate orbits of triples and
blocks. Use bitset clique search on the whole orbits of blocks that have
no repeated triple, aiming for a partial packing. At a leaf, take all
remaining block orbits avoiding triples already covered (even ones that
wouldn't work whole). Screen with an LP on the **counts** taken from
each orbit, respecting the remaining triple-orbit capacities. The
coefficient is how many triples of that class a single representative
block covers. Thus the screen does not require the extension to retain
symmetry. It's a floating-point search heuristic, not a claim of a bound.

For the promising cases, build the conflict graph on individual
surviving blocks (or suborbits). Grow a maximal independent set;
repeatedly choose a vertex outside it with few conflicts, evict its
neighbors, take that vertex and greedily refill. Maintain buckets by
number of selected neighbors. Short runs (5000 iterations) on an earlier version without fixing the 77 additional blocks gave 594;
using the translation subgroup and using just the second generator
fell short of that in this trial. Longer runs with no symmetry on the
two 440-block seeds from this group reached 604.

To repeat this preliminary group selection and the short runs (g++ -O3 -std=c++17
on each .cpp to make executables `frontier`, `harvest`):

```
python3 groups.py 100 34 35 >profiles
./frontier <profiles >leaves
./harvest 5000 0 profiles <leaves
```

The relevant profile is ID 100; the files use zero-based permutations.
I originally continued the profiles up through n=42. To refine ID 100,
I took its two leaves in order, changed the local stopping goal from 593
to 650 so as not to stop at the first improvement, and ran on 24 repeats
of this input with 420000 iterations, seeding by one-based line number.
This gave 604 on repeat-line 12 using the other starter `20040a040`.
In the subsequent refinement, the observed structure of sets with a
single point of B suggested the fixed matching used above. The result
is standalone, not obtained by shortening or extension from another entry.
