Start with the 3240 orbit code from `found/37-6-6` before adding its
last single word. `seed` encodes that core as n, w, unused, number of
generators, permutations (zero based) and orbit representatives (decimal
bit masks; bit zero corresponds to the first printed coordinate).
An earlier lift from 36 to 38 instead achieved 3400.

At each step add one or two points. List all free additions using at
least one new point, and solve a heuristic independent set problem by
tabu search on pairwise conflicts. Also enumerate trades removing
one word of the preceding code and adding two or three candidates
that conflict only with it. Filter trades by their cost in conflicts
with the free-word solution, and run a weighted tabu search including
those trades; weights are net gains in code size. `tr.cpp` performs
these searches; `make` gives the exact replay commands (g++, libstdc++).

One-point lift. Of 1713 free additions, the search finds 377 compatible
ones, giving 3617. The trade stage ties this size.
