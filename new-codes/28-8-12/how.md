Two disjoint copies of PG(1,13), called left and right. While searching
doubled projective lines (see also `../40-8-8/`) I found a seed of
4914 as a union of 13 orbits under the simultaneous PSL(2,13) action.
The search program `x.cpp` enumerates eligible orbits by extending
4-sets, pruning when an earlier 4-set orbit is present; it finds
high-weight cliques on the orbit compatibility graph using DFS. The
first three lines of `s13` give the generators, the fourth line the
selected orbits as bit masks. `x` ignores the fourth line.

Counting the ones on each side, these words have profiles (6,6), (8,4)
and (4,8); the (4,8) part is obtained from the (8,4) part by swapping
lines and multiplying by a nonsquare. Try enlarging the (8,4) part by
profiles (10,2), (11,1), (12,0), which are automatically compatible with
(6,6) and (4,8); then do the same on the opposite side.

A profile of words with few conflicts (as in `../41-8-8/`) showed that
the 546-word orbit within (8,4) has another orbit of alternatives, in
one-to-one correspondence by conflict: we can independently exchange
any selection of these pairs. `osub.cpp` enumerates possibilities for the
extra words, allowing those exchanges. Each allowed extra word imposes
some binary choices, so two such words can coexist if their Hamming
distance is at least 8 and the choices they impose are consistent. A
clique yields a consistent assignment. I searched for large cliques
invariant under a cyclic subgroup; an involution gave 25 extra words,
all (10,2), for a total gain of 50.

```
c++ -O3 -std=c++17 x.cpp -o x
./x 10 <s13
c++ -O3 -std=c++17 osub.cpp -o osub
./osub <s13
```

`make` uses the orbit representatives and these 25 words as seeds and
makes only the necessary exchanges. With no exchanges at all one gets
only one extra (12,0) word per side. A short unrestricted DFS had found
24 per side.
