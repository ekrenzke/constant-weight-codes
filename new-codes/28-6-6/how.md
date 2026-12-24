I searched for affine-invariant 4-packings by enumerating allowed orbits
and looking for a clique in the compatibility graph. With AGL(1,27)
acting on the first 27 points, fixing the last, this found an S(4,6,27)
(1170 words, missing point 27), but nothing larger. Simply adding words
is impossible because every four old points are covered. Removing an
orbit and refilling by local search also failed to increase the size.

For a new six U on old points, consider the 15 old blocks B meeting U
in four points (skip U if any meets it in five or six). Replace one
member p of each intersection by point 27 in B. Then every such B still
works with U and with every unchanged block. If multiple U hit the same
B require a common choice of p. The remaining constraint is that any
two changed blocks that previously shared a triple must lose a point
from that triple on at least one side. Adding U's in random order and
choosing p by backtracking, keeping earlier replacements fixed, gave
five new sixes; the following refinement gave six with 80 replacements.

Try adding further U (checking also for mutual compatibility), keeping
p's as variables. Propagate restrictions along the shared triples: if
one endpoint cannot delete any member of the triple, the other must.
Score a sample of proposals by sum of log remaining domain sizes,
minus penalties for number of changed blocks (encouraging reuse) and
number of still live shared-triple constraints. Commit the highest
scoring option that passes a backtrack search for a simultaneous
choice of all p's. The program arguments are number of new points,
sample size, two penalties, and last seed.

To rerun the search in this directory with GNU C++:

```
g++ -O3 -std=c++17 clique.cpp -o cl
./cl <28.in
g++ -O3 -std=c++17 ag.cpp -o ag
./ag 1 500 10 .10 8 <27.in | tail -1
```

The last three integers from `cl` are the orbit reps in `27.in`; its
permutations drop the fixed point from `28.in`. The search outputs seed,
size and word masks. `make` only needs `27.in` and `trade.txt` (extra
masks, then point indices to replace in development order); it is
independent of the implementation of C++ shuffle. Point 0 is the low bit.
