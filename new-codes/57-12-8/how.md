The classical Möbius plane of order 8 works well nearby (see
59-12-8, 60-12-8), but here it gave me only 374. Instead use the
nonclassical inversive plane from the **Suzuki–Tits ovoid**. This is
a different S(3,9,65), so its eight-point deletion patterns may behave
differently. Indeed, we can delete eight points with only **one**
concyclic quadruple. This leaves 377 blocks of size at least eight.

In PG(3,8), take infinity (0,0,0,1) and

    (1,x,y,xy + x^6 + y^4)    for all x,y in GF(8).

Use polynomial-basis integers mod z^3+z+1, indexing finite points by
x+8y (integer addition). Intersect with all planes, keeping the
nine-point sections: those through infinity come from affine lines in
x,y, the rest from setting the last coordinate equal to ax+by+c.
`suz.h` checks the sizes, number and intersection bound of the circles
explicitly. Remove infinity and points 0,4,13,15,18,20,24 (mask
18128913). The numbers of circles containing 4,3,2,1,0 deletions
respectively are 1,52,90,236,141. Keep those with one deletion; for
those with none, omit their lowest indexed point. Distinct circles
intersect in at most two points, which suffices for distance 12.

`./make` reruns this construction. `g++ -O3 -std=c++17 suz.cpp &&
./a.out` scans deletion patterns by size, keeping those within six
blocks of the ideal of no four deletions concyclic. To reduce repetition,
normalize an ordered pair to infinity and the origin by translation and
coordinate reversal, then minimize the finite mask under scalings and
Frobenius. For each pattern, also search as in 60-12-8 for compatible
extra blocks, choosing the omissions only after that search; none are
needed here. The output columns are length, mask, surviving circles,
'+', available additions, maximum simultaneous additions, search nodes.
