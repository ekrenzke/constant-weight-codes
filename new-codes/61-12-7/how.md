### A(61,12,7) ≥ 82

Use a group of order 18: `C3 ⋊ C6`, with the second generator acting by inversion. Its point orbits have lengths 18,18,9,9,3,2,2. On each of the first five, numbered locally as pairs `(i,j)` in `Z_h × Z_3`, the generators act by `(i,j+1)` and `(i+1,-j)`, respectively. On the last two orbits they act by identity and swap respectively. Develop the ten base blocks in `make` by this group. Their orbit lengths are 6,3,6,6,9,9,6,18,18,1. No pair of points repeats, so the distance is at least 12.

This came from my search over small permutation groups for packings of pairs by 7-sets. I first tried truncating transversal designs and lifting cyclic tactical decompositions by difference constraints, with no gain. The useful change was to allow mixed orbit sizes and nonabelian actions. I built actions as disjoint unions of coset spaces, limiting the number of fixed points of each nonidentity element (`small.py 10 7`, run with Python 3, was the relevant batch; it uses a heuristic signature to skip similar actions). I screened by looking for compatible profiles of block orbits, then searched the surviving cases more closely.

In `search.cpp`, a block orbit is represented by the set of pair orbits it covers. For short block orbits I generate 7-sets fixed by an element of prime order, checking the size of the covered pair set against 21 times the block orbit length. For full orbits I select points with all pair orbits distinct and full length. Group candidates by their profile (orbit length, and numbers of points from each point orbit in a representative). A profile specifies the degrees it uses and the pair counts it needs in and between point orbits. I enumerate compatible profile combinations by backtracking, also bounding intersections between orbits by counting incidences. I first do this with estimated full profiles before generating the full orbits, then with actual candidates. Within a combination I search for disjoint pair-orbit masks, breaking symmetry by independent permutations commuting with the action on as-yet untouched point orbits.

I initially targeted 81. Among the uncovered pairs of that solution there is a clique of size 7, giving one more block, on points 54 through 60 (zero-based). To rerun just the successful action:

```
g++ -O3 -std=c++17 search.cpp -o search
./make --action | ./search 60 | python3 finish.py > rebuilt.txt
cmp rebuilt.txt code.txt
```

The solver prints orbit lengths and bitmasks of the first nine representatives, then the 81 developed masks; `finish.py` finds and adds the last block. `./make` alone uses the resulting representatives, without searching.
