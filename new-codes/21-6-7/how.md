Start with the octads of the extended binary Golay code (built from
translates of the quadratic residues modulo 23). Use a translation,
negative reciprocal and a map fixing an octad pointwise to explore
Mathieu subgroups. In the stabilizer of a 3-set, act on the remaining
21 points. Sample generator pairs from such groups, keeping different
cycle inventories. This led to the group of order 24 in `base`.

`many.cpp` searches compatible orbits of 7-sets by random deletion and
refill. Compile with g++ -O3 -std=c++17, copy in ../../records.tsv and
feed the part of base before ` . ` as a line of stdin; arguments
16000 4 as in the batch search (random state varies with prior groups).
`m24.py`, `m24.cpp` (octad mask 1212447 as argument, Python output on
stdin), `mathgen.py` (reads mg24.out from m24.cpp) are for sampling
groups, not needed for the search with these known generators.

The orbit search alone got only 564. But there are 96 additional
compatible individual words, in 12 cliques of size 8 in the conflict
graph (`free.cpp`, compiled likewise, input base). So simply take the
least in each clique; `make` does this greedily after expanding the
orbit representatives from `base` under the two permutations
(A=bit 0, B=bit 1, etc). In contrast, the cyclic groups with
multipliers that I tried reached only 570 even with augmentation.
