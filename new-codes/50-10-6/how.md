### 74 blocks on 50 points

Use the alternating group on four letters, numbered from the identity
by breadth-first search with right multiplication by (0 2 1) and (0 3 1).
The points are seven coset spaces G/H with sizes 12+12+12+6+4+3+1;
`make` gives the subgroups as bitmasks and numbers each space by least
coset member. The ten starters in that file yield block orbits of sizes
12,12,12,12,3,6,6,4,6,1 by simultaneous left multiplication. The distance
condition means at most one common point.

I first tried groups of order 25 with two regular orbits on points,
without success. Many of my earlier constructions used coset spaces,
and adding point orbits allowed more flexible sizes for the block
orbits too. Extending the method up to seven point orbits gave the
present construction. To replicate the successful slice of the search:

    g++ -std=c++17 -O3 a4.cpp -o search
    python3 group.py 12 | grep '^A4 ' > group
    ./search 600000 group 1200000 200 7 0 50

I enumerate faithful actions, pruning via automorphisms. I search
projected block orbits subject to aggregate point and pair budgets;
then lift them via a bitset search for disjoint sets of pair orbits.
The search is capped at 600000 units of lift work per projection,
1200000 projection nodes and 200 projections per action. `profile`
contains n, block count, group order, number of point orbits and
sizes, number of block orbits, then each block orbit's size and
multiplicities in the point orbits. Output after that line gives the
group, subgroup masks, starters and their orbit lengths. See tried.md
for more groups tried.
