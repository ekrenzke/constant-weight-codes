# Order three, with five fixed points

The construction gives 67 blocks. The first 33 points are 11 columns of
size 3, rotated simultaneously. There are 7 invariant blocks using a
whole column and two fixed points, and 20 orbits of length 3. Of these,
11 use only moving points (pure rows) and 9 also contain one fixed point
apiece (mixed rows).

I searched quotient matrices, lifting them using offsets over GF(3).
`./make` reruns the search on just the successful fixed-point pattern
(`seed`) and converts to binary, checking intersections. It does not
need `code.txt`. The original search used:

```
g++ -std=c++17 -O3 p11.cpp -o patterns
g++ -std=c++17 -O3 s11.cpp -o search
./patterns < profiles | ./search 30000000
```

`profiles` are candidate counts, not solutions. Fields: n, target,
number of columns, number of fixed points, number of entirely fixed
blocks (zero here), invariant column blocks b, pure rows x, mixed rows m,
then the column weights in order (first b columns have invariant blocks).
Each weight is 100d + 10p + w, with p total incidences in pure rows,
w in mixed, d the number of doubled entries. A double can only be in
a pure row (a fixed point would be repeated with a moving point), and
uses up the column's internal pairs. Thus at most one per column or row,
none on the first b columns. Counts are chosen using b+3(x+m)=67,
Σp=5x, Σw=4m, p+w+[column<b]≤9 and nonnegative slack below.

`p11.cpp` first assigns colors (fixed points) to the mixed incidences.
A color used in two mixed rows must have those rows' supports disjoint;
there is room for at most two. The program enumerates missed colors per
column modulo permutations, checking that the first b columns each miss
the endpoints of a distinct edge on the five colors for the invariant
blocks. Extra fields in `seed` are the number of colors used less than
twice (one here, color 0 used once), 11 bitmasks of missed colors,
and b bitmasks of chosen edges.

`s11.cpp` then fills columns over the x+m rows. Pairwise dot products
must be at most 3 since each unit uses up three of nine pairs. Total
slack against all other columns is 3·10−4p−3w+2d. This is often zero,
an effective filter. Use forward checking on column domains, symmetric
row ordering, and check the analogous dot products on rows at the end.

`g3.h` gives each nonzero entry a variable over GF(3) for the offset
(or the missing offset at a double). Independent shifts of columns
and rows allow a spanning forest to be fixed at zero. A column pair
meeting three times in single entries needs the three differences of
offsets to be distinct: equivalently their sum is zero and the first
two differ. With a double and another common row, the other difference
must be the missing one. Two meetings at singles require distinct
differences. Eliminate equalities by Gaussian elimination, then
backtrack through the free variables subject to the disequalities.

I tried other order-three profiles at 38, notably 10 and 12 moving
columns, without finding a lift. For lengths 27–34 I also tried odd
orders 3, 5, 7 and some involutions without improving the table.
