As in 30-6-6, use my 27.in design found by clique search. This is
not obtained by extending my 30-code but another set of edits on
1170 blocks. With four extras, each edit has a choice of two possible
colors outside a given pair.

Each tuple (A,p,pairmask,col) is an orbit representative under 27
translations on the old points (ternary coordinates). For each image,
locate B, the block covering the old four A. Replace B by B-p+col;
add A with the two extra points given by pairmask. Since p is in A
and col is outside pairmask the two meet in only three points. This
is a gain of one, and neither edited word can conflict with unchanged
blocks. Masks have the first point in their low bit; p is zero-based
among old points, col zero-based among extras.

Search uses a CSP over the translation orbits. Two orbits for each
pair of colors, except one pair gets just one orbit, and choose
modification colors randomly, preferring balanced loads. Filter
orbits internally and precompute five kinds of possible collisions
between them, activated depending on the assigned colors. DFS with
minimum remaining values ordering and forward checking on bitsets.
Trying for all twelve orbits with random color patterns did not work
initially. One caveat: the search allows reusing B with the same
removed p; check separately that in this case col agrees too (`make`
assertion). Final code was checked independently.

```
g++ -O3 -std=c++17 clique.cpp -o cl
./cl <28.in
g++ -O3 -std=c++17 t3.cpp -o t3
./t3 4 100000 50 <27.in
```
The three masks in 27.in are from the cl run under the group fixing
one extra point. Last t3 line is 11 followed by 11 tuples as in make.
