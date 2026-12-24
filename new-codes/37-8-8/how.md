# 37, 8, 8: 2862 by adding a point to 2739 and trading

Start with the 36-point seed found in our team's search by e1f0000:
eight orbits of PSL(2,11) acting diagonally on three projective lines
of size 12. `seed36` gives the two generators and eight representative
8-subsets as integers (bit 0 is the first position). Append a zero.
Retain just a cyclic subgroup of order 6 (`sub376`), with six 6-cycles
and the new position fixed.

Look at displacing many old orbits at once. An insertion conflicts with an
old word if they share a 5-subset. For each candidate new representative
keep its set S of blocking old **orbits**, counting each only once. Allow
orbits shorter than 6 and require internal minimum distance 8. For the
candidate list, cap individual blocking **words** at 2 if the new bit
is on and 6 otherwise; these are heuristics, not necessities.

Select mutually compatible insertion orbits (roots). For each old orbit j
in the union of their S sets we also require a shift: a replacement of
exactly j's size with S = {j}. The shifts need to be compatible with
one another and the roots. Thus each new root scores its orbit length,
regardless of how much other rearrangement it requires. Start by pruning
roots infeasible in isolation. After each tentative insertion solve
for **all** shifts afresh, by smallest-domain branching with cached
preferences and a node cap. Keep conflict lists between roots and mask
out conflicting shift choices by precomputed bit masks. Alternate
random deletions with shuffled greedy insertion, normally putting full
orbits first and preferring non-decreasing steps; restart on stagnation.
This gives a trade moving 168 old words to shifts and inserting 123
more (21 root orbits, 28 shift orbits). `trade` gives gain : root
representatives : shift representatives. `./make` develops those and
keeps exactly the old words not in conflict.

`./search` in a scratch copy runs the original search with GNU g++
(`gen36.py` pads with three dummy zeros for `base37.cc`, which can
also shorten length-40 cores by dropping three positions). Solver
`mq.cc` uses orbit generators and takes CPU time cap, RNG seed and
subgroup suffix. With the local standard library the winning run stops
on reaching at least 120 gain. The structure-based `make` doesn't need
this randomized search.

I also tried shortening length 40 directly, independent shifts with no
group, order 11 and order 5, and other subgroups. C5 reached 2858
after symmetry breaking and extra insertions. Allowing short new orbits
was important: here the last three points of gain over a multiple of
six come from one short root.
