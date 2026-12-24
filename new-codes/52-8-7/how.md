Use the GF(7) cubic orthogonal array, seven whole groups and mixed
orbits, as in my `../53-8-7`. Here all three extra points cycle under
the multiplier (6,2) on the affine plane. Adding translations gives
an order-294 group. Search the mixed orbits by:

    g++ -O3 -std=c++17 oamix.cpp -o search
    ./make --search | ./search 9000000 0

The last eight numbers give the seeds (little-endian bit masks).
Together these add 1715 words to the 2408. As in 53-8-7 the mixed
orbits use ≤3 points from each OA group, ≤3 groups and ≤2 extras
(actually ≤1 in the result). As before, the group came from a sweep
via `python3 oamix.py 3` followed by deeper searches.

I had tried larger affine groups without imposing OA structure, and
got 4025 with group order 882, my previous improvement here. Also
tried appending words to a 49-8-7 based on the same OA with 21
translation orbits with reflection symmetry. The present solution
is independent of my other lengths.
