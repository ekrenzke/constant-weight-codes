Use the 2401 projective cubic graphs over GF(7), on eight groups of
seven, as in our 55-10-8 approach but without shortening. Distinct
cubics agree at most three times counting the point at infinity. Add
words supported on at most three groups, possibly also using a 57th point.
Develop under simultaneous cyclic shifts of group indices and simultaneous
cyclic shifts of labels. These symmetries need only hold on the extra
words, not on the cubics. Packed integers use bit 7i+j for label j in
group i, and bit 56 for the fixed point.

Random local search on the orbit graph gave ties of 504 extras but
no improvements. Shortening such a tie and dropping symmetry worked for
55, so here I sought *more ties*, looking for ones with unusual freedom
to add words after relaxing symmetry. For each tie, fix all but four
orbits and enumerate all possible replacements for the four. Deduplicate
and feed new ties back into this search. This yielded tens of thousands
of starts for the individual-word swaps. Most have very few or no
one-conflict swaps.

In `discovery/`, compile each with g++ -O3 -std=c++17, binary named after
source without extension. The pipeline was:

```
./gener 1 1 3 5000000 9 | python3 -c 'import sys;print("\n".join(sorted(set(" ".join(sorted(l.split())) for l in sys.stdin))))' >init
./near 1 1 3 4 <init >ties
head -50000 ties | ./filter 1 1 2 >pool
./swap 1 1 500 3 <pool
```

`near` was interrupted on a CPU budget; the source here instead stops
after reaching 50000 ties. The chosen tie is line 33387. `filter` indexes
candidates by 4-subset orbits, quickly ruling out words blocked by at
least three *orbits* in a given tie and then checking the rest word by
word. It outputs ties with free additions or neutral swaps, together
with all candidates meeting at most two old words in four or more
places. `swap` screens a subset with many neutral swaps.

Finally rerun promising ties with `replay.cpp`, using a longer search
and recomputing the candidates directly. `make` runs this from the
chosen tie. It swaps one blocked word in at a time, usually removing
just one word, refills greedily, and returns to the best solution on
stagnation. This yields **560 extras**. Not derived from another landed
code by adding or dropping a coordinate.
