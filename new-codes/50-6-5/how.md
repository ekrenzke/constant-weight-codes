### Two planes, then asymmetric completion

Take two copies of F5². Simultaneous translations and multiplication
by nonzero scalars, and exchange of the copies, give a group of order
200. Use six full orbits, then drop *all* symmetry for the remaining
561 blocks. This applies my method from 49-6-5 with the group changed
and the first two screening stages merged; it doesn't modify the
length-49 code. The same degree-four action with a nonscalar matrix
had less success. With seven orbits I tied the previous record via a
different group, but couldn't improve it even by small trades.

Search programs (g++ -O3 -std=c++20):

```
./make --group >group
./fast 6 200 1761 30000000 1 <group >cores
(head -5 group; sort -k6,6nr cores | awk '++a[$6]<=3 {print $1,$6,$7,$8,$9,$10,$11,$12}') | ./free16 50 50 250000 1761 16 1 >trials
```

* `fast` reads generators followed by normalizing permutations (GL2
  modulo scalars), to reduce equivalent choices of the first orbit.
  It seeks six mutually compatible full orbits by bitset clique
  search. For each clique, collect five-set orbits disjoint in triples
  from those six, even ones with internal conflicts. Score by a small
  fractional packing LP with one variable per remaining orbit counting
  added blocks divided by 200, capacity for each triple orbit equal
  to its size divided by 200, coefficient the number of triples from
  that orbit used by the representative. This screen only estimates
  the possibilities. Each line lists core number, group number, three
  padding zeros, score and starter masks (bit 0 is position 0).
* `free16` develops the six starters and tries to add individual
  compatible blocks by randomized local search, as in 49-6-5. I tried
  up to three per estimated score; sorting ties differently or changing
  the random state may affect outcomes. Core 7069402 scored 1770; of
  5310 eligible individual additions, 561 were packed. The final line
  of `trials` gives the winning masks, with additions after the colon.
  `make` just uses this one core and short restarts.
