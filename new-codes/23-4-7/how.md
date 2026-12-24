11,709 vs live 11,696. Inspired by the partition hint on Brouwer's
page, split 11+12. Use odd weights on the left so layers don't clash.
For 3+4, color triples on the left and quads on the right so that
sets differing by one exchange get distinct colors; take products of
matching classes, biggest with biggest. Annealing with two 5-cycles
on points and colors gave all 165 triples. The breakthrough was two
6-cycles on the right, rotating colors in cycles of lengths 6,3,1.
Tabu search (ctab.cpp) inserts a colored orbit and evicts all those
in conflict, briefly banning each evicted one. This colored 483 of
495 quads, giving 7,978 words. Less successful actions in tried.md.

For 5+2 pair the sum mod 11 with a round of the round-robin schedule
on 12. For 1+6 split 12 as 6+6: on even-even layers use five colors
from adding round-robin rounds (complement four-sets); on odd-odd
use six more from sums mod 6. For 7+0 complement a 35-word packing
of quads from tabu search (initially 33 by cyclic shifts).
`make` reruns the coloring searches (GCC), then combines the layers.

Final 11,711: `l23.cpp` enumerates potential new words with up to
three blockers (one direct addition); `tr23.cpp` uses the same tabu
method as at 61-10-8 with adjusted distance, gaining two in total.
