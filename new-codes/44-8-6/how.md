## Two extra points and six caps

I reconstructed a known type of Steiner system S(3,6,42) by coset-orbit
search with a6a0221's tools. Among many groups, AGL(2,3) on orbits of
24 and 18 points worked. The generators in `make` are coset actions of
translation by (1,0), swapping coordinates, and adding the second to
the first, using subgroups of indices 24 and 18. For the successful
search input, pipe `./make --orb` to a build of `../50-8-6/orb.cc`.
The seven base blocks generate 574 words covering every triple once.
The design itself is not new; no external codes used. I do not know of
a publication for this extension.

The idea, related to a6a0221's substitution trials in smaller lengths,
is to add blocks on a cap (five old points with no four on a block)
and a color (new point 42 or 43). For each of the ten triples in a
cap, its owner in the design must change. Replace one point of the
triple by the opposite color. Then two recolored blocks of the same
color cannot share an old pair: in particular each of the ten pairs
of the cap must be left by exactly one of the substitutions. These
choices are severely constrained. I got pairs but not triples of caps
with the same color. **Allowing two points to be replaced by both
colors on one block** relaxed this enough to give a triple; already
this plus a pair in the other color gave 579.

To get six caps, share the double substitutions across colors. Take
an order-three subgroup fixing three points and preserving both colors.
Use one orbit of three caps for each color. Corresponding caps share
an old pair; both demand the same modification to the owner of the
triple formed by that pair and a third point (different third point
for each cap, on the same block). Drop the shared pair itself from
that block, adding both colors. In total 54 single and three double
substitutions suffice. In `make` each decision digit is a bitmask
indexing which of three points to replace. The final test checks
that no triple repeats.

To repeat the search:
```
g++ -O3 -march=native search.cc -o search
./make --design | ./search >words # decimal masks, same order as code.txt
```
For each conjugacy class representative, enumerate caps of the
first color up to cyclic rotation. Backtrack through their ten triples,
adding all rotations of each modified owner and checking for conflicts.
Take two internally compatible orbits, flip the colors on the first
and check compatibility between them. This succeeded with the third
order-three representative. Previous attempts included pure symmetry
searches on 44 points, using only single replacements and involutions
interchanging colors.
