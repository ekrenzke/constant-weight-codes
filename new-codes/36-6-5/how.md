### 11 translation orbits on F₂⁵, four partial spreads and all four label triples

This is a separate search with the same geometric idea as in 38-6-5
and 41-6-5. Use 32 points and four label positions. A triple on the
points has differences forming a line of PG(4,2): three nonzero vectors
with XOR zero. There are 155 lines and 32 triples per line, forming a
single orbit under translation.

1. Choose eleven 5-point seeds with all 110 triple lines distinct.
   Translate to get 352 words (no repeated triple).
2. Color 35 of the 45 remaining lines with the four labels; lines of
   the same color may not share any direction. For each such line,
   extend its eight plane cosets (include zero in the line to get a
   plane) with its label. This adds 280 words without repeating a
   triple: each line gives a fresh orbit of point triples and every
   point pair appears with each label at most once.
3. This instance misses direction 4 in **every** color. Extend each
   label triple by a point pair of this difference, greedily avoiding
   repeated triples. This adds all four possible words of that kind.

Search reproduced by `make`:

* `seeds.py` enumerates candidate 5-sets containing zero up to their
  sets of lines. `gen36s.cpp` chooses a random prefix (sample among the
  first 256 options at each step), then enumerates all cliques extending
  this to eleven or twelve seeds once the residual graph fits in
  256 vertices. This worked much better than greedy all the way to
  ten seeds or imposing order-three symmetry on six seeds.
* Degree filter: if a nonzero direction has p lines left, at least
  max(0,p−4) of those lines must remain uncolored. Sum this requirement
  and divide by three for a lower bound on uncolored lines. Aim to leave
  just ten lines uncolored after eleven seeds (or four after twelve).
* `color36.cpp` tries to choose these uncolored lines explicitly,
  branching first on a direction with the largest outstanding need.
  Then color the other lines with four colors in order of fewest
  available colors, breaking ties by largest remaining degree in
  the intersection graph. `dev36.py` expands the first successful
  pattern and adds the four label triples.
