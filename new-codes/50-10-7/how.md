## 405 by two Fano trades

This builds on d901472's 404 here (`how404.md`, `search404.cpp`,
`seed404`, `make404` with 404 suffix added to the referenced files).
As there, split the coordinates into seven groups of seven and a
spare. The new code uses the following.

* 60 two-group words by rewiring the Fano bundles of the 404.
  Each pair of groups has a special (spare + two Fano lines) and
  one or two plain words. In `seed`, the first seven rows give
  local point masks for these, in order by neighboring group.
  Match first to first for the special and reverse the remaining
  masks at one end for the plains.
* Two new target words, using respectively groups 01 and 23,
  in each group the unused Fano line 52 (as bit mask), plus the
  same point x = coordinate 44 (zero-based) of group 6 in both.
* 343 graphs of ui²+bi+v over GF(7), i = 0..5; in group 6 use u.
  Relabel each group by a permutation (the next six rows, and in
  group 6 map u=0 to x). A graph meets each of the 60 at most twice;
  it meets a target in three points exactly if it goes through x
  and the two corresponding lines. Then replace a graph point in
  the intersection by the spare. Remaining seed rows: 7b+v and
  group omitted for each of the 13 affected graphs.

### How found

I tried annealing label permutations alone on a fixed rewiring,
but the resulting modified graphs clashed with too many specials.
The key was to free the assignment of the six lines per vertex to
edges **as well** during annealing. This temporarily ignores the
plain words. Swapping lines changes the effective Fano incidence
pattern even up to symbol relabeling. The x point was constrained
to occur in specials towards groups 1 and 4 only.

`flex.cpp` scores by residual conflicts with specials and among
modified graphs, choosing a drop greedily. If a graph hits both
targets drop x; otherwise favor x unless dropping another point
prevents more conflicts with specials. Two modified graphs
previously shared x and at most one more point, so need checking
only when both keep x. A zero yields a feasible abstract pattern.
`fit.py` then looks for an isomorphism with bundles obtained by
permuting the 4+3 type half-edges locally in the 404 construction,
checking the target masks against these and comparing point-to-line
incidence sets. This works because each abstract line was required
to be one of the six other than mask 52 in the four target groups.

To rerun the search (C++17 g++ on this machine; stochastic results
may depend on platform; `lines` gives initial special masks):

    g++ -O3 -march=native flex.cpp -o flex
    ./flex 5 <lines >ofx
    python3 fit.py
    cmp newseed seed

`./make` regenerates directly from the compact seed, checking every
intersection. Live TSV read before claiming the result: 403.
