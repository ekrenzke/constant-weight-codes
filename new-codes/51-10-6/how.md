### 82 blocks on 51 points

Use the order-18 group G = S3 × C3 in normal form b^i a^j,
with o(a)=3, o(b)=6 and b^-1 a b = a², the same group as at n=59.
Take the disjoint union of six coset spaces G/H of sizes 6,6,6,6,9,18.
In `make`, each H is a bitmask on the labels 3i+j; each space is numbered
by least coset representatives. Develop the eleven starters by simultaneous
left action, giving 79 blocks, then add three more blocks from unused pairs.

To repeat this search:

    g++ -std=c++17 -O3 ad.cpp -o search
    python3 group.py 18 | grep '^M3x6r2k0 ' > group
    ./search 400000 group 1000000 200 7 0 2 51

The method is as at n=57: enumerate actions with at most seven point
orbits, enumerate profiles fitting the aggregate pair budgets, then lift
by choosing compatible starter blocks with disjoint pair orbits. `profile`
lists n, block count, order, number and sizes of point orbits, number
of starter blocks then orbit size and row multiplicities for each of
them. The search output also gives subgroup masks, starters, and extra
blocks (marked by 0 instead of an orbit size). Earlier searches for a
fully symmetric improvement were unsuccessful. Here we allow up to two
extras by checking necessary row-wise leave conditions during profile
selection and then searching the leave graph for 6-cliques after lifting.

In this run the search stopped after adding one extra block, i.e. 80
blocks. I then checked this code for further free 6-cliques (`./make |
head -80 | python3 extra51.py`) and added two more greedily, reaching
82. The three extra blocks taken together form a partition of nine
points in the orbit of size 9 and nine in the orbit of size 18.
