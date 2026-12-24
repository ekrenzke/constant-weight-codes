### 104 blocks on 59 points

Let `a` have order 3 and `b` order 6, with `b` conjugating `a` to its
inverse. This is S3 × C3. Use seven transitive actions on the left
cosets of the subgroups encoded in `make` (bit 3i+j is b^i a^j).
Point orbits have sizes 18, 18, 9, 6, 6, 1, 1. The nine starters give
block orbits of sizes 18,18,18,18,9,9,9,3,2. The program develops them
and prints the incidence vectors. Meeting in at most one point gives
distance at least 10.

I tried cyclic groups first (101 blocks) and also found 102 with this
group on six point orbits, matching a separate 102 by the requester
using a cyclic group of order 9. Trying more rows in my own search
gave 104; C5 ⋊ C4 also gave 103. Run as follows to find the 104:

```
g++ -O3 -std=c++17 clq.cpp -o clq
python3 group.py 18 | grep '^M3x6r2k0 ' > groups
./clq 1000000 groups 2500000 600 7 2 59
```

See `../47-10-6/` for the projected profile search including argument
meanings. Here I use a faster lift step: for each starter, keep the
set of candidates as an array of nonempty machine words indexed by
their offsets. When choosing one candidate, intersect each remaining
set with the complements of the incidence vectors of each of the new
pair orbits. Use scalar checks instead for sufficiently sparse sets.
The lift budget counts words visited. `profile` has the successful
projection, with a row of seven multiplicities per starter. No claim
of exhaustive search.
