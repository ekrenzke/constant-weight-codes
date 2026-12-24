### Two-point switch from n=51 gives 85 at n=53

Use my 82 blocks on 51 points (`../51-10-6`), developing the same
starters and adding the same extras. Now free the pairs for three new
blocks on the old points by changing some points to the two new ones
in old blocks. The inserted blocks each consist of three points from
the 18-point orbit and three from the 9-point orbit. All three blocks
meet at point 26 (zero-based), whose occurrences in old blocks are
greatly reduced. The two new points are both used in one old block.
See `make` for details of the changes.

One-point switches (`../52-10-6`) could gain one block but I didn't
find two compatible switches gaining two at once. A two-point switch
can free a whole triangle in one old block. I searched by generating
potential new blocks with at most eight pairs from the old code,
trying triples, checking each individually and also pruning by
two-block compatibility. To check a set of blocks, recursively assign
new points to old blocks involved in conflicts, so every old pair that
would conflict loses at least one of its endpoints, and old blocks
using the same new point have disjoint remainders. Also prune
heuristically on the sum of the costs (numbers of pairs in conflicts).

    g++ -std=c++17 -O3 double.cpp -o double
    ./double 8 < ../51-10-6/code.txt

Line 1 gives the three inserted blocks as bit masks; subsequent lines
list old block index (zero-based), new contents as bit mask.
