Use eight groups of seven labels, one group per element of GF(7) plus
infinity. A cubic graph contains a polynomial's values in the finite
groups and the cubic coefficient at infinity. Distinct degree ≤3
polynomials agree at most three times counting infinity: equal leading
coefficients drop the degree of the difference.

Delete these (group, label) points: (0,0), (4,0).
Keep all 1764 avoiding cubic graphs (any ≤4 evaluations are independent).
Anything using just three groups hits each graph in at most three
points. The problem then is how many such extras we can mutually pack.

Use the C8 × C7 starter from d5a5a94's orbit search (line 16504 of
`ties`; see `../56-10-8/how.md` and its `discovery/` directory). Eight
base blocks under simultaneous shifts of groups and simultaneous shifts of
labels give 448 extras before shortening. 21a3fb1 identified this starter
as promising given its five orbits of words with just a single conflict,
and reached 370 after shortening and staged local search. An earlier
screening of 51 starters at length 53 had been less successful.

An earlier `../55-10-8/sw.cpp` takes the same approach, now considering
only words of types 3+3+2 and 4+2+2. Enumerate candidates by their support
on three groups; use the conflict count induced by the old words meeting
at least two of these groups, computed with bitmasks on pairs followed by
a final pass for contributors meeting all three. This filter can miss
conflicts on just one group; the subsequent conflict graph is exact, though.
Successively use caps 1,2,2,3,3,3 on the filter cost. Each stage swaps
among this set and the old words. Greedily add free words; otherwise swap
in a random word with one conflict (occasionally two or three), rolling
back to the best on stalls. Begin each round from the best in the last.
Arguments are deletion bitmask (bit 7g+i for group g, label i), first
and last RNG seed and target extras. Screening seeds 1..20 after short
pilot runs got 371 at seed 20. That version ran that seed. Not by shortening
another landed result. A prior attempt at small augmenting sets around
the 370 solution found no gain.

### Cap-four refinement

Inspired by the improvement at 55, try `../55-10-8/param.cpp`; shortening
from the switched starter was not as good (best 370 among 24 seeds).
Instead apply two more stages at cap three and two at cap four, each with
400000 steps, after the previous best run with `sw.cpp`. For refinement
use seeds i=1..5, inverse kick rate 13i, stall interval 1000. Seed 2
was the first to yield 372. The extra `replay` argument asks `param.cpp`
to use the ≤3-group portion of the intermediate code from standard input
as the starting state. That version ran both searches. Not by shortening a
landed code.

### Current version: 373 extras

The previous results deleted label 1 at group 4, not label 0 as now.
I screened the 25 inequivalent deletion patterns (two distinct groups,
up to shifts) with both the original and switched starters. The switched
one replaces the fifth representative by 1342390339 as at 56. Short
runs at caps 122333, 50000 steps per cap, inverse kick rate 42 and seeds
1 to 3 reached 368 for this new deletion pattern (mask 268435457).
I tried longer runs with this mask on the switched starter (seeds 17..27,
200000 steps, kicks at 1/48, caps 12233344); `make` runs seed 21.

`lazy.cpp` implements the above search with the same arguments and
stages as `param.cpp` (see length 55). Rather than constructing the
whole conflict graph, it indexes words by their four-subsets. To find
the neighbors of a word on first use, union all the corresponding lists
excluding that word itself. As before the final code is not a shortening
of another landed result.
