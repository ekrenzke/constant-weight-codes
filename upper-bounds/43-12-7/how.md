# A(43,12,7) ≤ 34

Compile the modules for `S44End` as in `../44-12-7/how.md` and `CWBounds`,
`S44Geo`. In `bounds/lean/`, build the following additional files in order
with `lean -j1 -o NAME.olean NAME.lean` on the same import path, then run
`lean ../../limits/43-12-7/proof.lean`. Each name is a module in that directory.

```
Plane43 Risk42 Pack43 Geo43 Basics43 Match43 Trans43 Rows43
Gaps43 SplitQ43 Two43 Center43 Leaves43 Final43 Reduce43
```

Suppose we have 35 blocks. Each pair of points lies together at most once.
The number of **ordered** disjoint pairs of blocks is at most 30 by summing
squares of point degrees. We use the same string test as at 44: 25 blocks
that each meet seven disjoint groups of six once have symbol counts
5,4,4,4,4,4 in each group. But this gives 25·24 − 7·(5·4 + 5·4·3) = 40
ordered disjoint pairs. So we cannot have 25 such blocks.

* A degree-seven point gives seven groups by removing it from its blocks;
  all 28 other blocks are transversals. At a degree-six point, take the six
  groups from its blocks plus the six uncovered neighbors as a seventh group.
  At least five of the 29 other blocks must miss one of the six blocks.
* Counting over the degree-six points now forces equality, with 30 points of
  degree six (U) and 13 of degree five (F). The disjoint pairs are a matching
  of size 15; call the 30 paired blocks S, and the five remaining blocks R.
  See `../../experiments/d92073f/count43.md` for the two numerical arguments.
  Each U-point lies on one R. Each S meets all R at its five U-points;
  it also contains two F-points. The R all contain the same F-point o.
* Join U-points if they lie on no common block. Each closed neighborhood
  has size five, and nonadjacent points have at most one common neighbor.
  In the full seven-point closed neighborhood of x (including its two F
  neighbors), each block has one point plus a second if its mate contains x.
  Counting these five extra incidences forces x into a clique of size four
  or five (`SplitQ43`). These cliques partition U, so at least two have
  size five by counting modulo four.
* Within each five-clique T the five F-neighbor pairs are distinct. The
  five S missing T all meet every pair. Two disjoint pairs would allow only
  four different two-point covers. The pairs thus form a star, with center
  w and five distinct leaves f(x), x in T. Every S meets T plus w once:
  at most once by noncollinearity, at least once by the neighborhood count
  since an S cannot contain five leaves. Hence an S contains f(x) exactly
  when its mate contains x.
* The leaves for two disjoint cliques cannot repeat: otherwise five blocks
  would share two points. A center misses precisely its own five U-points,
  since its five blocks meet 25 different U-points. Any S through it contains
  a leaf of its own star (the mate must meet its clique). So the center and
  the **other** star's leaves form a six-set meeting every S at most once,
  hence exactly once by counting. The remaining six F-points apart from o
  form another such group. Together with the five R minus o this gives seven
  groups and 30 transversals, a contradiction.
