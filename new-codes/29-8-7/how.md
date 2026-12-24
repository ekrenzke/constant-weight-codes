I sampled coset actions, following the suggestion to look for groups
with few fixed points (inspired by 3ef8b53's work). The successful one
is a group of order 63
acting on 21+7+1. `group` is label, n, target, number of generators,
then generators as lists of images, zero-based.

To repeat the group search **for this action**, compile pax.cpp with
g++ -O3 -std=c++17 and run `./a.out 38000 <group`. It computes orbits
of quadruples and grows 7-sets from their least quadruple orbit. Keep
7-set orbits using any quadruple at most once, and pack by a bounded
weighted clique search, preferring large orbits, breaking ties by high
compatibility degree. This gets 374 words at length 29. `seed` gives
the final orbit representatives as integer masks; `develop` expands them.

No single word could be added. In a local search I noticed that all
24 words supported on the first 21 points could be replaced. So in
finish.cpp keep only the 350 other words, then pack the 360 compatible
7-sets on the first 21 points by the same clique solver, stopping at
28. This yields 378. The 30-8-7 result is from the same 374 seed, not
from the 378.
