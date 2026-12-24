PSL(2,11) on 55 points gives a useful start. I got this action while
trying small-index subgroups as point stabilizers, up to conjugacy;
the points are cosets of an order-12 subgroup. I also tried shifts and
multipliers, multiple copies of smaller linear groups' actions, and
nonabelian regular groups extended by automorphisms. Full PSL symmetry
alone gave only 1045, so I tried completing a large partial solution
instead. `g++ -std=c++17 -O3 all55.cc && ./a.out < search55.in` prints
the large solutions found under the group (size >=990, then a summary).
Input is n, stopping threshold, seconds, seed, generator count, then
generators on coordinates numbered from 0. The program generates orbits
of sextuples avoiding repeated triples and searches sets of them having
disjoint triple orbits, trying heavier orbits first. Use the four orbits
on the first line, size 990 in total, given by representative bitmasks.

I kept that core as in 55-8-6, but did not use its completion. I
tried adding four points with various subgroups acting, including C11
(fixing the four) and actions of order 4, 6 and 12 on all 59 points.
The best intermediate solution, 282 extra words, tied the table. It
has a cyclic symmetry of order 6 (cycling three of the four new points).
I tried many small trades from similar solutions; instead what worked
was a structured trade followed by a global SAT search for completions.

Specifically, inspecting the 6-sets of old points meeting each core
word in at most two led to 165 groups of size 7 and eleven of size 10
(just group the sets related by changing one point, then take unions).
Call the latter stars. The same groups account for all the usable
4- and 5-sets. In the tie each extra word consists of a subset of one
such group and zero, one, or two of the new points. Call a word with
two new points a double. Each pair of new points occurs in at most 13
doubles, since the corresponding 4-sets must be disjoint. The tie
used 75 doubles. I tried changing these to squeeze in a 76th. I kept
the 15 star doubles fixed; for the rest I walked locally through valid
packings with at most one double per 7-group. I succeeded with a
5-out, 6-in move. Replacing the other words is much less local!

For each such packing I asked for exactly one non-double on each
7-group, plus 42 non-doubles on the stars, retaining the tie's counts
per star per new point. This is a small CSP with 207 variables; I
filtered domains by the doubles, propagated forced choices, tried
bounded backtracking, then exported hard cases to CNF (one positive
clause for each remaining slot, and binary negative clauses for
incompatibilities across slots). CaDiCaL found completions. No
at-most-one clauses needed: if a model picks two choices in one
slot, either suffices. `make` expands the core, groups and the tie by
symmetry, applies the double change recorded in `repack` and replays
the SAT solution, always taking the slot with fewest choices. The
third line of `repack` gives indices in the changing domains, omitting
forced choices. `make` also checks size, weights and every triple.

Search details (C++17, -O3 -march=native):

* `./make --core` prints the core masks in the input format for
  `out6 k`; save the latter's output as pa2,...,pa6 for k=2,...,6.
  `or55z 59 < subgroup` generates the order-six orbits in z59.5.15.
  `echo z59.5.15 42 | w55z 2750000 1` searches by tabu: insert
  high-gain orbits, evict conflicts and mark them tabu, occasionally
  perturb or restart. Near ties also check for small trades. `orbits`
  stores the tie's representatives (the 282 line before the minus sign,
  starting from column 4). Masks have bit i for point i, starting at 0.
* `mkdir -p sat; ./make --input | ex 2000 8 0 2000` runs the random
  walk and exports CNFs and variable maps. `order` just reproduces
  the historical ordering via indices into the sorted group and tie
  lists. The zero turns off a deeper repair option. The first number
  gives trials, the second steps per trial, the last DFS node cap.
* One such exported plan, `sat/a10.map`, gave 1273 via CaDiCaL. I
  kept its doubles (the lines starting with 0 whose masks have two
  high bits set), and repeated the walk and SAT approach, now seeking
  77 doubles, with an additional ranking step. Save `./make --input`
  as `gb`. Run `python3 rep.py 76 >rep1.in` to change the doubles.
  Use `gen77 500000 10 0 1 <rep1.in | head -956 >out77` (I used
  a time cutoff) and `rank77 out77 x 0 <rep1.in | sort -nrk3`.
  This ranks the plans by sum of log domain sizes after arc consistency
  (repeatedly deleting options incompatible with another entire slot),
  skipping those that don't survive. Forty earlier hard cases chosen
  without this ranking were UNSAT.
* Plan 191 worked. Run
  `awk 'NR==191{for(i=2;i<=NF;i++)print 0,$i}' out77 >plan`
  and `free59 plan test 0 <rep1.in` to export CNF. I ran CaDiCaL
  (defaults) in run-apart. Select masks (second column) from test.map
  if the first column is a positive literal in the model; take them
  greedily in order, dropping conflicts if needed. Pipe these masks
  to `./make --encode` to generate `repack` (different models can
  work). Normal `./make` uses only Python 3, no search programs or SAT
  solver.
