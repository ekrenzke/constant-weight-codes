I tried translations of a large cycle and small multiplier subgroups,
initially fixing the remaining points. The order-three multiplier on
38 points gave 323 at length 39 but did not gain much from more fixed
points. It worked better to swap pairs of points according to the
translation parity. As at length 44, after searching for complete
orbits I then broke symmetry for extra words.

Here positions 0–37 transform by x ↦ ax+b mod 38, with a in
{1,7,11}; 38 is fixed and the two pairs 39,40 and 41,42 swap for odd b.
Seven complete orbits of sizes 114 three times and 38 four times
gave 494 words. There were 23 compatible additions from five other
orbits (8 of 38 twice, 4 of 19, 1 of 19 and 2 of 114). Total 517.
`make` develops the seeds under the two generators (translation
and multiplier). For each partial orbit a mask selects the words
in order of increasing integer value (bit i means position i).

To repeat the successful search:

```
g++ -O3 -std=c++17 search.cpp -o search
./search <input.txt
```

Input starts with length, target (set to stop on this solution),
shuffle seed (zero for decreasing representative order), number of
generators and number of extra normalizer permutations, threshold
480 for attempting additions, then the generators and normalizers as
zero-based lists. The last output line gives size then starters as
bit masks, then individual additions marked with plus signs.

I enumerate orbits on weight-eight words using that the four highest
positions of a maximum representative must themselves be a maximum
representative among four-subsets. After internal compatibility checks
there are 21,663 candidate orbits. Search for cliques of compatible
orbits (those covering disjoint orbits on four-subsets), by decreasing
orbit size. The first representative must be maximal also under
normalizers. At or above threshold enumerate all individual words
avoiding covered four-subsets, then search their compatibility graph
for a clique by greedy coloring and branching (skip graphs over 512
vertices). No optimality claimed.
