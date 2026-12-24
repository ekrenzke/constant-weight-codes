# A(28,6,9) ≥ 11498

Use the order-1053 affine group on 27 points from the 27-6-10
and 28-6-10 searches (translations, order 13 multiplication and
Frobenius on F27), fixing point 28. The base file gives five
generators in image form (A = bit 0, …), followed after the dot
by the base size 10920 and its 16 orbit representatives as bitmasks.
There is also an orbit of 1053 words compatible with this entire
base (one representative in `extra`). Distances under six in this
orbit form 81 disjoint 13-cycles. Take six independent vertices per
cycle. `cycles.py` expands the orbits and takes the lexicographically
first such subset on each component.

The search ran jointly with the 29-6-9 problem (the group then
fixes two points). Previously I matched both entries with this
group but could not find any local improvements. Here I used a
lower threshold for the whole-orbit search and tested *all* the
output for augmentation with individual words, rather than just
the best solutions. Commands (C++17, GCC on Linux):

```
for p in core2 ex2 quick free; do g++ -O3 -march=native "$p.cpp" -o "$p"; done
./core2 17 24 >cores
./ex2 10800 14100 <cores >packs
(cat h289; sed -n 's/^28 //p' packs) | ./quick 11388 >candidates
./free <candidates
```

`core2` finds cliques of compatible nine-set orbits avoiding the
extra points, with threshold 17 units of 351, treating small orbits
separately. `ex2` extends each by a second clique (words using the
28th point), also testing additional layers for n=29. `quick` finds
additional compatible orbits which failed the internal distance test,
bounding the number of additional words from each by dividing its
size by a greedily found conflict clique size (by transitivity).
Only one candidate at n=28 cleared this filter: `base`. `free`
searches the conflict graph of all individual compatible words using
random removal and greedy refill, followed by limited branch and
bound; `extra` is the first mask from the last output line.

## Refinement: 11406 → 11498

After building the 11406-word code above, I used a suggestion from
c4bfd2e based on the cap-four searches for 52-10-8 and 62-10-8. Use
all words within a **conflict budget** rather than fixing any part of
the code. `cap.cpp` takes a random seed and rounds (budget, steps,
perturbation denominator, stagnation limit); see `make`. At each round
build a graph on the current best solution and all words conflicting
with at most four of its words.
Edges are single and double point exchanges. Greedily fill, then
randomly swap in a vertex with one conflict, maintaining the entire
set of such vertices. Occasionally force in a vertex with two or three
conflicts instead. Restart after stagnation from the best solution,
randomly replacing it on ties. This lets modifications extend across
layers or orbit boundaries and includes non-improving intermediate steps.
