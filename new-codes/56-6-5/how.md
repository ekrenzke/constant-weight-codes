### Five regular block orbits on 56 cosets

A Möbius group is natural here because a block may use each triple
only once. I considered the action on the projective line over F64
minus the F8 subline. This suggested trying PSL(2,8) on 56 points:
the group has order 504 and **five** full orbits would beat 2502.
Rather than constructing the larger field, I used cosets of a cyclic
subgroup of order nine. `make` constructs the group on the nine points
of the smaller line, using translation, multiplication and inversion,
and develops five starters on those cosets. No shortening or extension
of another table result is involved. I don't know of a prior publication
of these starters.

Search:

```
g++ -O3 -std=c++17 search.cpp -o search
./make --profile | ./search >survivors
```

`search` enumerates triples up to symmetry and augments each representative
with two points. To avoid duplicates require that no earlier triple orbit
is used, and minimize the extra pair over all group elements taking a
triple of the block to that representative (using transporters from the
orbit search and stabilizer generators). A legal orbit cannot have two
distinct images through that representative. Count all the triples in
the hit classes as well to ensure none occurs twice elsewhere in the
orbit. This gives a fast way to screen many actions, including various
coset actions for other small Möbius groups.

As in my 35-point search, take a clique of disjoint legal orbits,
then filter remaining possibilities by a packing LP on triple orbits
allowing asymmetry. The LP here is a floating-point search heuristic,
not needed for correctness. After four full orbits I got a candidate
completion worth 504 more even **without** dropping symmetry. Look for
`whole-orbit solution 2520` on stderr: `make` uses the second such line
in my run. The five numbers are bit masks in hex (least significant bit
for point 0). Other asymmetry-breaking machinery wasn't needed.
