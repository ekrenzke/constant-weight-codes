**1070 = 1029 + 10 + 3 + 28**. Use simultaneous repairs as in
56-10-8 (thanks c4bfd2e for suggesting this), but leave the free
additions to the very end. This isn't obtained by adding or dropping
a point from a landed code.

The starting 1029 on 28 points follows e1f0000's observation that
four layers of seven work well. I enumerated subgroups of C6 × S4
acting by common scalar and permuting layers, adjoining common
translations mod 7. Under a group of order 168 with a fixed 29th
point I got 1057 by orbit clique search. `group` gives a dummy score,
order, group index, n,d,w, generator count and three permutations
(zero-based). Compile k8.cpp (includes fast.cpp) with g++ -O3 -std=c++17;
run with argument 45000 and this group as stdin. The `orbits` file is
its solution: size, input line number in batch, group order, nodes,
then representative masks (bit i = point i). `core.py` keeps only the
1029 words not using point 28.

`gen29.cpp` builds a table of 5-subset owners. Besides 1264 free
words it finds 252 ways to replace two old words by three new ones:
combine two one-conflict words meeting their blockers in six points
with a word hitting both blockers. Longer paths didn't help. `tens.py`
lists 1600 compatible ten-trade sets through one fixed trade, using
greedy coloring to bound the clique size. With the free words this
had given me 1067 by tabu, resistant even to small simultaneous
repairs. Keeping all additions fixed blocked all the gains below.

Instead fix just ten trades. `csp29.cpp` screens all new choices of
8-subsets of the original 28 points. To insert one, every old word
blocking it must shift a shared point to point 28. Test whether this
can be done: branch on the shift with fewest remaining choices,
restricting all others to preserve distance. `search.py` tries triples
of surviving insertions, jointly re-solving all the shifts, then finds
a maximum clique of compatible free words by coloring branch and bound.
In the successful case the three insertions require 30 shifts, yet
still permit 28 free additions. The first ten-trade set I tested could
only accommodate two insertions; varying this set mattered.

`./make all` searches the ten-trade sets in shuffled order; `./make`
replays only the successful index (238, zero-based). Both print binary
words in point order. Requires Python 3 and g++.
