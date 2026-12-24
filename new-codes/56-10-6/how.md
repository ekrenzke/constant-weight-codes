### 94 blocks on 56 points

This uses A4 similarly to my construction at 50 points, but with
8 point orbits. In `make`, the group elements are enumerated by BFS
from the identity by right multiplication by (0 2 1) and (0 3 1).
Take the disjoint union of the coset spaces A4/H, with each H specified
by its bitmask. Each space is numbered by least member of each coset.
Develop the eleven starters by simultaneous left multiplication. The
block orbits have sizes 6,6,12,12,12,1,12,12,6,3,12. Common points of
any two blocks number at most one.

To repeat the successful part of the search:

    g++ -std=c++17 -O3 rev.cpp -o search
    python3 group.py 12 | grep '^A4 ' > group
    ./search 3000000 group 3000000 500 8 0 56

The idea is to enumerate group actions, pruning isomorphic cases via
automorphisms, then fit possible orbit multiplicities to the aggregate
pair budgets, then lift by looking for starters without collisions on
pair orbits. See `profile` for the successful projection (n, block count,
group order, point-orbit count and sizes, block-orbit count, then for
each block orbit the size and starter multiplicities). Output after
that line gives subgroup masks and starters. This heuristic search caps
lift work at 3M units per projection and uses at most about 3M nodes
and 500 projections per action; it prunes via mask comparisons under
sampled automorphisms fixing all H. Other groups/orders and smaller
numbers of orbits (see tried.md) didn't improve 93. Ordering rows by
increasing size puts the small orbits first, often with fewer possible
assignments, making it practical to go to 8 rows here.
