Use translations on C2 × C18, cycling three further points
(by the shift of the second coordinate modulo three). Adjoin
the order-three map (i,j) ↦ (i+j,9i+4j), simultaneously cycling
the three further points. These generators act on 18i+j for the
first 36 coordinates (numbered from zero). Three orbits of length
108 form a code; another orbit of length 36 supplies four more
words when we drop the symmetry requirement. This gives 328. Not
obtained by changing length from another entry.

I came to this group by trying affine actions with a cyclic group
of multipliers. Earlier attempts with a single cyclic translation
and extra tail permutations reached 323; trying noncyclic abelian
translations with automorphisms (one per conjugacy class of cyclic
subgroups) gave 324, enough to try augmenting nonsymmetrically.
That gave 327 with translations fixing the three extra points;
a broader search allowing translations to act via cosets of
small index yields this slightly stronger result.

To reproduce the final search:

```
g++ -std=c++17 -O3 search.cpp -o search
./search <input.txt
```

Input: length, goal, random seed (zero means deterministic), counts
of group generators and normalizer elements, minimum core size,
then permutations as lists of images. Enumerate orbits, discarding
those in which two words intersect in at least four positions. A
maximal representative's four highest bits give a maximal 4-set
among their images; use this to reduce candidate generation. Find
compatible sets of orbits by DFS, using disjointness of sets of
4-subset orbits as the compatibility test. Normalizer pruning is optional
(not used here). At core size ≥320, list all individually admissible
additions. For lists of at most 512, do a second compatibility
clique search, pruning by greedy coloring. Output rows are sizes
followed by orbit seeds and individual additions (prefixed by +).
`make` develops the three seeds and selects four images of another
seed by a mask after sorting, with point i encoded by bit i.
