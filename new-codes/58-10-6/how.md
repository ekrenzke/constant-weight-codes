### 102 blocks on 58 points

Use S4 acting on coset spaces of sizes 4,6,6,6,12,12,12. `make` lists
the subgroups as bitmasks and eleven starter blocks. Group elements
are numbered in BFS order from the identity using right multiplication
by (0 3 2 1) and (0 1); points are numbered by space then by the least
member of each left coset. The block orbits under simultaneous left
action have sizes 24,6,24,6,6,1,12,3,12,4,4. Each pair is used at most
once.

To repeat the successful part of the search:

    g++ -std=c++17 -O3 ad2.cpp -o search
    python3 group.py 24 | grep '^S4 ' >group
    ./search 400000 group 1000000 200 7 0 2 58

I first had 100 blocks via mixed cycle lengths (15+15+15+5+5+3), but
switched to nonabelian groups and more point orbits. The search enumerates
actions with up to seven orbits. For each, project to row sizes, i.e.
enumerate candidate block orbits by the multiplicities of points chosen
from each row, fitting the pair budgets. Lift by assigning starters so
that pair orbit masks don't overlap. See `profile` for the successful
projection: n, block count, group order, number and sizes of point
orbits, number of block orbits, then for each block orbit its size
and the starter multiplicities. The search also allows up to two extra
blocks as at n=51,57, but here the best result was fully symmetric.
