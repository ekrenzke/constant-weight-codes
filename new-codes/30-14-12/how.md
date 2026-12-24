Search at (30,14,12) in three stages. The previous lower bound, 36,
has a cyclic attribution in the table. I recovered that size from
scratch using simultaneous shifts of three nine-point blocks, with
three points fixed. For each orbit I reject overlaps >5 internally,
then take compatible orbits by clique search (reducing the choices
for the first orbit by independent rotations, simultaneous multipliers,
block permutations and fixed-point permutations). I also tried shifts
on two blocks and searched the single long cycle with fixed points,
without improvement.

That code of size 36 is maximal under adding single words. To trade out
k words for k+1, I indexed all weight-12 candidates by their sets of
conflicts with old words, keeping sets of size at most k. For each
deletion set I took candidates indexed by any subset of the deletion
set and searched for a compatible clique of k+1. The cyclic group
speeds up both the indexing and the loop on deletion sets. The first
size-36 code searched yielded no trade for k=1,2 but a gain for k=3.

All three deletions were from the *same orbit*. So I tried deleting
that entire orbit. All 108 compatible candidates use none of the
three fixed points, in contrast to the 27 retained words each using
two. An exhaustive clique search now finds 12 compatible candidates,
giving 39. `make` expands the three retained orbits and repeats the
clique search. To reproduce the full search (GNU C++17):

```
g++ -O3 -march=native allblocks.cpp -o a
g++ -O3 -march=native trade.cpp -o t
g++ -O3 -march=native replace.cpp -o r
./a 30 12 9 3 36 450000 | grep 'best 36' | head -1 >seeds
./t 4 <seeds  # three-for-four trade (mask 21) on first orbit
./r <seeds    # replace whole first orbit
```
