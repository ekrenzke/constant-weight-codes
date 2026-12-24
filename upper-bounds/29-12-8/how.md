# A(29,12,8) ≤ 23

The d=12 table on the live Andw.html still showed 22–26 on recheck.
This lowers the local upper bound from 25 to 23. It does not settle 22
versus 23. Our earlier [proof of 24](upper24.md) is retained for context
(its file is now `OldBound.lean`). It is not needed to prove 23.

Put the olean of `../../bounds/lean/CWBounds.lean`, Mathlib and this
directory on LEAN_PATH. From here, in Bash, run:

```
for f in Base29 Gram29 Reg29 Two29 Budget29 Extract29 Layout29 Graph24 \
         Mask29 Num29 Plane29 Adj29 Fast29 First24 Min24 Second24 Kill24 \
         Cert24 Bridge24 LoBit29 Ext29 Search29 Conclude24 J Pair24_{0..68} \
         Checks24 solution; do
  lean -j1 -s65536 -o "$f.olean" "$f.lean" || exit 1
done
```

Run sequentially to limit memory use. Some files take minutes. The 69
`Pair24_` checks are independent, so they can also be split between
machines. All computations are kernel checked.

## Finding a small configuration

Restrict to 24 words. Call the points' degrees d and put l = 8 − d.
Use D(u,v) = 2 − |u ∩ v| off diagonal, zero on it, with row sums R.
By [the moment identities](no-full.md), degrees are at most eight.
For a point of degree eight all its incident words have R = 0.
Otherwise, if there are no such points, put b = Σ max(0,l − 2).
Since Σ(l − 1) = 11, exactly 18 + b points have degree seven. We have

    R(u) = Σ_{x in u} (l(x) − 1) − 2,
    Σ R = Σ d(l − 1) − 48 ≤ 18 − 2b.

A word with R positive contains at most 5 + b points of degree seven.
So some degree-seven point has sum of R over incident words at most
five: otherwise 6(18 + b) ≤ (5 + b)(18 − 2b), impossible. If instead
a degree-eight point exists, use that one; then Σ R ≤ 16, since
at that point d(l − 1) falls two short of 6(l − 1) and all other
points contribute at most 6(l − 1).

Take the star of words through this point. Keep outside words meeting
every star word twice. At degree eight this gives 16 words. At degree
seven it gives m ≥ 17 − 5 = 12 words. Each discarded outside word costs
at least one unit of D between it and the star in each direction, so
in either case the total ordered D among retained words is at most
2(m − 12) + 8. While any positive entry remains, removing a word at
one end removes at least two units. Thus we can select twelve words
with ordered D at most eight, and among these eight with all D zero.

At degree eight, the other 28 points are the edges of K8 on the star
words: each appears twice, and distinct words share exactly one such
point. At degree seven the regular-point identities (`Reg29`) give
21 doubles and seven singles, one single per star word. Complete the
star by adding the singles together with the center as an eighth word.
Each retained word meets this new word twice too (its eight edges have
16 ends of which 14 lie on the original seven vertices). Consequently
all twelve words are spanning 2-regular graphs on eight labels.

## Finite exclusion

There are 3507 such graphs. Number them in increasing edge-mask order.
Use two compatibility relations: exactly two common edges for the core
of eight, and at most two for all twelve. Among the twelve, at most
four unordered pairs can fail the first test. Minimize the first two
core graphs lexicographically over vertex permutations and core order.
There are three possible first graphs (cycles 8, 5+3, 4+4), and 69
starting pairs in all. `First24` and `Second24` prove coverage.
`Kill24` and `Cert24` check additional exclusions of candidate third
graphs by explicit permutations producing smaller starting pairs.

For each pair, branch on taking or skipping the least remaining graph,
intersecting candidate masks on taking it. After selecting eight exact
graphs, seek four more graphs under the weaker compatibility condition.
The search certifies that every compatible completion has at least nine
ordered failures. `Bridge24` and `Conclude24` connect this computation
to the counting proof. `Fast29` supplies proved adjacency lookups. To
find the index of the lowest set bit, `J` looks up its power of two
modulo 3517 and checks the result by shifting, falling back to log₂;
this greatly speeds up kernel reduction without trusting the table.
