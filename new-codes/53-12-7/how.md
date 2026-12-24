# A4 packing: 53 points, 59 blocks of size 7

I wanted a small number of point and block orbits under a common group, so that even all possible incidence counts between orbits could be searched. After trying cyclic groups with mixed orbit lengths without success, I tried actions on cosets of different subgroups of small noncyclic groups. Here the successful group is the alternating group on four symbols, realized as translations on two-bit vectors extended by a rotation of order 3 cycling the three nonzero vectors. The point orbit sizes are 1,1,1,3,3,4,4,12,12,12. These are fixed points, C3 quotients, the natural four-point action and regular actions, respectively. The block orbit sizes are 1,1,3,3,3,4,4,4,12,12,12. `make` develops one representative from each under this action. Point degrees are 7 (11 points) and 8 (42 points).

To repeat the successful part of my search from this directory:

```
g++ -O3 -std=c++20 many.cpp -o many
python3 groups2.py 11 10 53 0,4,3,14 | ./many 200000 > regenerated.txt
```

The Python code enumerates subgroups up to conjugacy, their actions on cosets and possible incidence submatrices between two orbits. Build the first row by taking unions of orbits of the row stabilizer on columns and propagate by the group, rejecting any internal repeated pair. The group parameter 14 encodes the binary matrix with rows 01 and 11.

The C++ code tries multisets of these actions on rows and columns (up to 11 and 10 orbits here; I originally also allowed up to 12 column orbits), filtered e.g. by fixed-set incidence bounds for elements of prime order. It enumerates point degrees per orbit, then fills a matrix of incidence counts up to permutation of identical actions with the same degrees. Pruning uses e.g. that a block meets at most 58 others and any two row orbits have only their product in pairs available. For each completed matrix, search for an actual equivariant incidence submatrix in each cell. By transitivity it suffices to check for multiple intersections between row orbits by comparing the first row of one against all rows of the other (tracked in bit masks). The node cap is per profile; this is a construction search, not a classification.
