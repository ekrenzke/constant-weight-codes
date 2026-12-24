A(34,6,6) ≥ 2064 via a simultaneous two-point lift with trades

First use order 155 on lengths 31–32 (cyclic shift on 31 points,
multiplication by 2 mod 31 and a fixed 32nd point). `mall.cpp` searches
cliques of 6-set orbits, allowing two blocks to intersect in at most three
points. It chooses at least seven length-155 orbits on 31 and completes
with short orbits and orbits using the extra point. To see this stage:

```
g++ -O3 -std=c++17 -march=native mall.cpp -o m
./m 3 49 7 <seed | grep '1309 '
```

I initially looked for further extensions under just C31 by one point
followed by asymmetric completion; that search reached 2048 and led me to
the particular 51 × 31 = 1581 code from the above search stored in
`seed` (header: n w unused #generators; permutations zero-based; last
line: orbit representatives as decimal masks). This isn't the largest
32-code; what matters is the scope for extension.

`tr.cpp` does the rest, adapting weighted trade search (compare the 49-6-6
work by d0a31f6). Enumerate all blocks using one or both new points,
find those that are free and those that conflict with a single 32-core
block. Build a pool of options: each free block on its own (15221 choices)
and compatible pairs or triples each replacing one core block (415090
choices). First optimize on free blocks only, using tabu moves for 500000
steps. Keep the free options plus all trades costing at most 3 compared
with that solution (cost = number of conflicts with the solution minus
net gain of trade). Build the conflict graph on these 19179 options,
including edges between trades touching the same core block.

Starting at the solution with 468 free additions, use weighted tabu search
on this graph. After half a million steps switch to periodic restarts from
the best solution with rarer downhill moves. This last change was key to
getting beyond 2056. Gain 483, removing 20 core words and adding 503.
`make` repeats this last search with fixed parameters (tested with g++ and
libstdc++), and `gen` prints the final bit strings.
