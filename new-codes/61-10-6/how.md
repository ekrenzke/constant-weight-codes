### 112 blocks of size 6 on 61 points

Use the group C10 × C5 on itself (coordinates x+10y), on two sets
of size 5 by its projections y and x−y mod 5, and on one fixed
point. The full orbits each have a starter consisting of five group
elements and one point in a size-5 orbit. All ten cosets of 0 × C5
extend by the fixed point to blocks. Each size-5 orbit also extends
by that point. See `make`. Every pair occurs at most once, as checked
by `check_code.exs`.

This came from generalizing my mixed cyclic method (`../58-10-6/`)
to small group actions on unions of coset spaces. I'd already tried
the case of a *single* 10-point orbit and the fixed point under
order-50 groups unsuccessfully, and various cyclic groups.

I compiled the .cpp files with g++ -O3 -std=c++17 and used
`./abstract 24 64 5 100000 200` to get profiles. These are
(n, total block count, group order, number of point orbits, lengths,
number of block orbits, then for each block orbit its length h and
how many points a block takes in each point orbit). I selected the
profiles with a regular point orbit, order >=36. The successful one
is in `profile`. To repeat its lift:

```
python3 group.py 50 >groups
./general 10000000 groups < profile
```

`abstract` uses the replication deficit idea of `../58-10-6/`.
`group.py` generates multiplication tables (here a direct product
from the metacyclic family). For each group `general` finds the
subgroups up to conjugacy, tries the faithful unions of coset actions
of the specified sizes, and for each profile seeks compatible starters.
For a starter with orbit length h we may assume a representative
subgroup T of index h fixes the starter. Generate the starter a T-orbit
at a time. When new pairs are formed, their group orbits must total h
times their number and be disjoint from all previously used pair orbits.
Since each step adds a T-invariant set of pairs, this test prunes right
away. Then backtrack for starters with disjoint pair-orbit masks,
prioritizing the smallest remaining list. As before these are searches,
with budgets and heuristics, not proofs of nonexistence.
