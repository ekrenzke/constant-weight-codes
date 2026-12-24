Extend 5415 at 40 (see `../40-8-8/`) by two points, gaining 513 by
trades. This follows my length-41 approach but here a direct addition
can use both points, and paired replacements may use different new
points. Work with an order-38 subgroup H: generate by simultaneous
translation and by negating, swapping copies and exchanging the two
new coordinates. (Like the diagonal PSL, this preserves the base.)

Compile `../41-8-8/pwide.cpp` to `pw` and `grow.cpp` to `grow` using
`c++ -O3 -std=c++17`. Commands:

```
./pw <seed.txt >cand
./grow cand subgroup.txt 3 <seed.txt
```

`pw` works under the diagonal PSL and counts conflicts with the seed.
`grow` develops into H-orbits, allowing (i) direct additions with zero
conflicts, and (ii) single-new-point words with just one conflicting
seed word, removing the latter's H-orbit. Combine pairs of compatible
replacement orbits removing the same seed orbit; require positive gain.
Then pack these trades using a compatibility graph (require disjoint
removals and compatibility of additions). Maximize total gain via
iterated partial destruction of the current solution and regrowth via
randomized depth-first search. The 3 is a CPU time limit on that
heuristic. `make` uses the winning moves (each row: orbit removed or
zero, then one or two orbits added). I also tried cyclic translations,
various multipliers and ordinary branch and bound, with smaller gains.
