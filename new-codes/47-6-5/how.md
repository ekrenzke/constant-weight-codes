### A hole in the coloring (1413)

Keep the 32 cyclic orbits from 9e2ace0's construction below, but
choose the partial coloring to **leave an old point untouched**.
The 36 colored translates of {0,9,20} in `make` avoid 16 altogether.
So {16,43,44,45,46} is also admissible: any old block with at most one
extra point meets it in at most two positions, and each colored block
meets it only on the two chosen extra points. This gives
32 × 43 + 36 + 1 = 1413. I don't know of an earlier publication.

0ff6c42 found the new coloring and last block together by local search,
trying d0a31f6's idea of asymmetric additions (see 45-6-6). I generated
promising partial seeds on the same model as 9e2ace0: seven orbits of
size 129, then nine of size 43 involving the new points. I filtered by
approximate fractional packing on the remaining triple orbits, with
a capacity per difference for each label. The winning seed is just the
old 1376 seed omitting the cyclic orbits of 0x200004080021 and
0x400001008011. It appears as line 3 of `search.in`, which lists seven
partial seeds tried, each preceded by a core ID and heuristic score,
then decimal masks (including full expansion under the multiplier).

```
g++ -std=c++20 -O3 free.cpp -o free
./free 47 43 150000 1413 0 1 <search.in
```

This takes the indicated orbits under cyclic translations on 43 points,
enumerates **individual** compatible additions, then repeatedly fills
greedily and kicks in a block preferring one triple conflict and low
removal timestamp. The winning output line before the colon repeats
the seed with the actual size instead of the score; after it come the
additional blocks as individual masks. Two complete orbits reappear
and the rest are the colored blocks and final block described above.

Below is the earlier account of the 1412 search; the final coloring in
`make` is now the new one, and `color.cpp` is the earlier search only.

### Break symmetry twice

Keep a block if and only if none of its ten triples is repeated. I chose 43 because a cyclic code of 33 orbits would improve the table, and by using the order-three multiplier 6 this might be done with only 11 starters. Direct search on 47 points with that multiplier stalled at 10. Instead I used a chain of subgroups:

1. On Z/43 search for 7 compatible orbits under translation and multiplication by 6. This uses the same program as 58-6-5: breadth-first orbit generation, filtering by counting covered triples to remove orbits with repetitions, then bitset clique search with first-vertex reduction by units. This yields many 903-block partial codes.
2. Adjoin four points. Drop the multiplier. For each partial code search recursively for compatible cyclic orbits. With one new point in a block we can assign any one of the four labels, checking that the six pair differences are unused up to sign for that label. I got 32 cyclic orbits in all (1376 blocks), not 33.
3. Drop translation symmetry too. For the solution used here, each of the translates of {0,9,20} supplies a free block with any two of the first three new points. Random greedy already sufficed. To optimize, number the translates by i, adding 9i to the given triple. Color as many as possible by three colors indicating which of those three new points to *omit*. The translates intersect iff indices differ by ±1, ±6 or ±7 (9×7 = 20 mod 43); such pairs share only one old point and need distinct colors. A backtrack by increasing number of uncolored indices got 36 colored. Total 1412. No immediate addition or one-for-two trade remained.

To repeat the search:

```
for s in clique adjoin color; do g++ -std=c++17 -O3 $s.cpp -o $s; done
./clique 43 43 6 7 5000000 > partial
./adjoin 4 < partial > cyclic
./color
```

I used line 4 of `cyclic` (first starter `235`, penultimate `80004014001`). Starters are hex masks, bit 0 for point 0. In `make` each consecutive group of three cyclic starters in the first 21 is represented by its first mask, using the multiplier. The final string in `make` is the output after the colon from `color`, zero meaning skip. This result does not follow by extension/shortening of another table result.
