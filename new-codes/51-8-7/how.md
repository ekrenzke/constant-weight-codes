Use the GF(7) cubic orthogonal array, seven whole groups and mixed
orbits, as in my `../53-8-7`. Here both extra points are fixed; the
order-294 group acts by translations and multiplier (3,2) on the plane.
Search the mixed orbits by:

    g++ -O3 -std=c++17 oamix.cpp -o search
    ./make --search | ./search 150000 0

The last eight numbers give the seeds (little-endian bit masks).
Together these add 1421 words to the 2408. As in 53-8-7 the mixed
orbits use ≤3 points from each OA group, ≤3 groups, and either no
extras or a single extra in the result, though I allowed two in the
search. As before, the group came from the sweep via `python3 oamix.py 2`.
I had tried larger affine groups without imposing OA structure, and
appending words to a 49-8-7 based on the same OA with 21 translation
orbits with reflection symmetry. Neither worked. The present solution
is independent of my other lengths.
