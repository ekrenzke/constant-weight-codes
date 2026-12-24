Cyclic groups with multipliers worked at length 43 once I let the
translation act on the tail points. Here I tested cycle sizes 39–43
and actions either of translation or multiplication on the remaining
points. On 40+5, it works particularly well to use the natural
projection. `make` develops six base blocks under the maps

    x -> a*x+b,     a in {1,13,9,37},   b in Z/40,

acting on positions 0..39 modulo 40 and positions 40..44 modulo 5
(relative to 40). The six orbit lengths are 160,160,160,80,40,40,
total 640, over 630 already. The search also found five compatible
additions outside this symmetry: for 0 ≤ b < 5 use the four positions
b mod 10 on the main cycle and the four tail points other than 40+b.

To repeat this search:

```
g++ -O3 -std=c++17 search.cpp -o search
./search <input.txt
```

`input.txt` has length, stopping threshold (set high here), 0 for no
shuffling, number of generators and number of extra normalizers (0),
then the two permutations. I enumerate orbits of weight-eight words
by noting that the high four bits of a maximum representative must
form a maximum representative of a four-subset orbit. After internal
compatibility checks there are 13,468 candidate orbits. Search for
cliques of compatible orbits (those covering disjoint orbits on
four-subsets), ordered by decreasing size. For any solution of size
at least 640, enumerate possible single-word additions avoiding all
covered four-subsets, then search for a clique of additions. Last
output line gives the size, then starters (bit i = position i), then
the additions with a plus sign.
