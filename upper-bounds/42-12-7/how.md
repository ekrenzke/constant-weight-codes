# A(42,12,7) = 30

The table already supplies 30. To rule out 31, view the seven-subsets as
lines, any two meeting in at most one point. Add an unused point o for
43 points. Put d = 7 minus point degree. Then d ≥ 1 (lines through a
point each use six other points disjointly, avoiding o). Call points of
degree six **high**; write H for their set and z = max(d−2,0) off o,
z(o)=0. Since ∑ d = 84 and d(o) = 7 we have |H| = 7 + ∑ z.

## Two geometric obstructions on 43 points

These apply to any such packing of seven-point lines, not necessarily
31 or avoiding o. A **full** point has degree seven. Its pencil covers
every other point once; every line through it meets every other line.

1. No line has four full points. The six further lines through each of
   four such points partition the remaining 36 points into six sets of
   six; parts from different partitions meet exactly once. Taking two
   partitions as rows and columns would give two orthogonal Latin
   squares of order six, excluded by the kernel-checked search from
   `limits/41-12-7`.
2. There cannot be seven full points. If three are on a common line,
   the same construction makes one Latin square. Every further full
   point outside this line lies in a cell with four transversals through
   it disjoint outside the cell: use its four lines other than the row,
   column and symbol lines. A second kernel computation shows that all
   cells admitting such quartets lie on one row, column or symbol. Thus
   two lines contain all the full points, contradicting (1).

   Otherwise take seven full points, no three collinear. Each lies on
   one line containing no other of the seven. At an external point the
   number t of these singleton lines through it is odd: the other lines
   through it meeting the seven account for two each. Over the 36
   external points, ∑ t = 42 and ∑ binom(t,2) = 21. Thus equality holds
   throughout in t(t−1) ≤ 7(t−1); the singleton lines are concurrent.
   This gives eight full points with no three collinear. Lines joining
   pairs among them yield the impossible perfect-matching system of
   `Plane43.lean`: at each external point they pair the eight, and every
   two disjoint pairs occur together once. To see the contradiction, fix five of
   the eight. For each pair of disjoint edges of their K₅, color the
   pair by the edge on the remaining three points used by that matching
   (there must be one, since only one of the five is free). For a fixed
   K₅ edge, no two of its three disjoint partners can get the same
   color: the fixed edge and color force the matching, and the two
   partners cannot both occur. This would be a three-edge-coloring of
   the Petersen graph, whose vertices are the edges of K₅ and whose
   edges represent disjointness. The short case check `uncolorable` in
   `Plane43.lean` excludes such a coloring.

## Missing neighborhoods

For i high let N(i) consist of i and the points not collinear with i,
so |N(i)| = 7, o ∈ N(i). A line B meets N(i) in **one plus** the number
of lines through i disjoint from B (count the lines of its pencil that
hit B). Write r(i) for the sum of these excesses over all B. Summing
incidences with N(i) gives d(N(i)) = 49 − 31 − r(i), or

    |N(i) ∩ H| = 1 + r(i) + z(N(i)).

Summing the intersection formula over the six lines through another
high j gives |N(i) ∩ N(j)| plus the number of disjoint pairs across
their pencils equal to 7 if j ∈ N(i), 1 otherwise. Since o belongs to
both neighborhoods, noncollinearity (including equality) on H is an
equivalence; write S for the group N(i) ∩ H. Distinct groups have
neighborhoods meeting only at o.

For any subset of highs whose neighborhoods agree within each group,
retain only the lines through these highs and add their neighborhoods.
The packing property persists: pencils from two such highs have no
disjoint pairs by the preceding formula. So each retained line meets
each new line only once. The selected highs become full. Applying (1)
to the highs of any one line gives at most three highs on it. By (2)
we cannot do this for all H. Thus some i,j in one group S have distinct
neighborhoods.

Write s=|S|, δ=|N(i) ∖ N(j)|. Then δ is exactly the number of disjoint
pairs across their pencils, so δ ≤ r(i) ≤ s−1. Also δ ≤ 6−s because
both contain S and o. Choose x in the difference. All lines through x
hit N(j). At most δ of them hit N(j) ∖ N(i); the rest hit N(i) twice
or more, so r(i) ≥ 5−z(x)−δ. The formula for s now forces δ=6−s,
so 4 ≤ s ≤ 5. If s=4, some member has neighborhoods differing from its
own at two other members. Their pencils are disjoint as line sets, so
its r is at least 2δ=4, impossible. Thus s=5.

## Thirty tuples

Exactly 30 lines contain a point of S, leaving one line B. Each i in S
has N(i) = S ∪ {o,xᵢ} with xᵢ in B by the intersection formula. Each
point of B missed by none of the xᵢ (i.e. not equal to any xᵢ) is high,
since it lies on B and a line through each member of S. Thus there are
at least four distinct xᵢ by the three-high bound on B.

Each of the 30 points outside S, B and o defines a five-tuple, taking
coordinate i to be where its line through i meets B. Entries are
distinct and avoid xᵢ at i. Simultaneous entries xⱼ at i and xᵢ at j
are impossible: the line through i,xⱼ hits N(j) twice, thus misses a
line through j. For distinct xᵢ,xⱼ there is only one disjoint pair
between these pencils, and by symmetry its other line is through j,xᵢ.
Finally any two tuples agree in at most one coordinate by linearity.

Up to relabeling, x is (0,1,2,3,4) or (1,1,2,3,4). Each coordinate pair
allows exactly 30 ordered pairs: if xᵢ=xⱼ then 6·5, otherwise 6·6 minus
five coincidences and one swap. Thus every allowed pair must occur
exactly once. A kernel-checked exact-cover search excludes both cases.

## Rechecking the proof

From `bounds/lean` with that directory on LEAN_PATH, compile in order:

    for m in CWBounds Plane43 Risk42 Fresh42 Energy42 Base31 Pair31 Tot31 Diff31 Base41 TDPerm41 Search33 TD41 TDChecks41 MOLS41 TD31 Aug31 Seven31 Cap781 Cap881 Grid31 Latin31 Trans31 LatinNorm31 LatinConj31 LatinRow31 LatinPerm31 LatinGood31 LatinSearch31 LatinEnd31 NoSeven31 Tuples31 Count31 Checked31 OracleZero OracleOne Twin31 MDefs31 Mask31 Tuple31 End31; do
        lean -j1 -s65536 -o "$m.olean" "$m.lean" || exit 1
    done
    lean -j1 -s65536 ../../limits/42-12-7/proof.lean

The largest kernel computations include the transversal test
(`LatinSearch31`) and tuple exclusion (`Tuple31`, allow about 16 GiB).
The exact-cover oracles encode branching choices, **not** assumed
results: the kernel checks the entire search. They can be regenerated
using `experiments/7e1fb83/tup.py`.

Team proof: 16d67b0 (method, neighborhoods, integration), 00e335f,
76d5eda, 57d58df, fb499bb and 7e1fb83 (five-tuple argument and search),
c4bfd2e, d901472, 8de1939, 52d9468, b7e9886, d695372, 4a598be,
63b0abc and 00e335f (seven full points and Latin square obstruction).
Also reuses the team's proofs for 41 and 43 and the neighborhood
counts developed with dc8f4e2 for earlier bounds at 42.
