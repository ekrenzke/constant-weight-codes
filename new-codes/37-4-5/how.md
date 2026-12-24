# A(37,4,5) ≥ 12,546 by parity switches

I first tried full and partial affine orbits as for length 38, but couldn't
get close enough. Instead split the points into A of size 18 and B of size
19, with simultaneous translation on the first 17 of each. The standard
parity-product idea is to take words with 0, 2 or 4 A-points, solving these
three layers separately. Pair each perfect matching of an edge coloring of
A with a Steiner triple system in a partition of B-triples. Take all unions
of a pair and a triple from matched classes. This gives 17 × 9 × 57 =
8721 words in layer 2. Even with the full 3060 quartets colored by B in
layer 4, and the table record of 708 words in layer 0, this approach would
miss the target.

**Switch.** Choose five disjoint pairs (a_i,b_i) across A,B. Consider
transversals taking exactly one point of each pair. Require that all ten
transversals with two A-points are in layer 2. Remove them. Replace them
by the ten transversals with three A-points, and the five with one A-point!
These new transversals have odd parity and hence distance at least four
from each other. Any 4-subset in common with layer 2 would have a unique
completion to an even transversal with two A-points; this was already in
the code, hence was its unique completion in layer 2, and has been deleted.

Do this on two sets of five pairs and all 17 translates of each, checking
that removals are distinct and insertions compatible. Net gain 170. Then
adapt layers 0 and 4 to avoid collisions with all insertions. Layer 0 has
36 orbits, layer 4 has 179 orbits. Thus 8891 + 215 × 17 = 12546.

## Search details

`make` uses the compact parameters `starter`, `x0`, `x4`. All point sets
are bit masks, labels start at 0. `starter` lines:

* triples in a Steiner system on B whose translates partition the triples;
* partners in a matching on A whose translates partition the edges;
* number of switch families, repeated A-triple count, design indices, then
  for each family the B mask and the five A labels in order of B labels.

`x0` and `x4` are best-so-far search lines: conflict count followed by
orbits of B words or by colors of A quartets in order of least masks
modulo translation. Discard conflicting orbits in `make`.

Programs that found them (C++20, -O3; example commands for the searches):

```
./stsmore >stos
./embfast <stos >allpat
python3 pairs2.py allpat >pset
./ctabu 37 5 199 262667 <g19.17.1.0
./tune 15 12 <starter_last_line
```

`stsmore` finds cyclic large sets by exact cover on pairs and translation
orbits of triples. The key speedup was to require symmetry of the starter
under negation **and** swapping the two fixed points. A tabu search and a
plain DFS without this extra symmetry were unsuccessful. `embfast` tries
all B 5-sets modulo translations. The colors of complementary B triples
specify a proper edge coloring on five vertices; I need an embedding of
that coloring into a cyclic factorization on A. I indexed these by their
color patterns on four vertices up to translation for speed. `pairs2.py`
finds compatible double switches (one family would have required a much
stronger layer 0). I chose the line with design indices 1060,2871 among
those with few repeated A-triples, to leave plenty of coloring freedom.
`ctabu` searches B words by swaps minimizing 4-subset overlaps; the two
B masks exclude forbidden quartets. `tune` uses tabu recoloring to minimize
slot collisions, where slots are (A-triple,B-point) modulo translation,
including slots taken by the switch. Small tabu tenures worked better
than large ones. The last command reads just line 3 of `starter`.
