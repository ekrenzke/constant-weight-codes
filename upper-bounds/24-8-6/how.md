# A(24,8,6) ≤ 84

Any pair lies in at most five words, by counting triples (none can repeat). Thus each point occurs at most 23 times. If there were at least 85 words, consider first the case where some point ∞ occurs 23 times. Every pair through it must attain the bound of five. The words through ∞ give 23 lines of size 5 on the remaining 23 points, five through each point, with at most one line per pair. First we classify this small incidence structure without assuming any symmetry.

## Wave equation in the link

For incidence matrix I, write IIᵀ = 4 Id + J − A and IᵀI = 4 Id + J − B. Here A joins points sharing no line and B joins lines sharing no point. Both graphs are 2-regular. Since AI = IB, on any pair of cycles the incidence values F satisfy

    F(i−1,j) + F(i+1,j) = F(i,j−1) + F(i,j+1).

Thus the diagonal difference F(i,j) − F(i+1,j+1) is constant on antidiagonals. By telescoping the equation holds for steps k in place of 1. Taking k equal to either period forces invariance by that step on the other cycle as well (values are binary). Hence an incident pair of cycles must have lengths comparable by divisibility, or we get an all-one rectangle. Length 4 is impossible: take opposite points on such a cycle and their common line. The equation at step 2 makes the line two steps along its cycle also contain both points.

Any nontrivial cycle partition of 23 into parts ≥3 other than 4 has two coprime parts. Indeed if no such pair exists, a part 3 or 5 divides every part; otherwise all parts are ≥6 and the cases of two and three parts are tiny. Points on coprime cycles share a line whose period must be a multiple of both. Since 21 and 22 leave too few vertices, only 3 and 5 with line period 15 work. Apply this to the line partition: either we have a 23-cycle or we get a point cycle of length 15. In the latter case the remaining point cycles must be 3 and 5 (8 is coprime to 15).

On equal odd cycles (15 or 23), incidence is circulant up to reversal. Indeed either the diagonal difference above vanishes identically or there is a constant antidiagonal of ones. In the latter case antidiagonal differences, constant along diagonals, vanish since all diagonals intersect that antidiagonal. Thus on each such point cycle the points on one line have no repeated nonzero directed difference: translating the line would repeat a pair.

In the 15 case consider the common line of points on the 3- and 5-cycles, of line period 15. It contains only one point of each small cycle since translating by that period (3 or 5) preserves those incidences. It would need three further points on the 15-cycle. Their directed differences exclude ±1 and multiples of 3 or 5: the corresponding line shifts already share a point from a small cycle in the latter case. But any such triple modulo 15 repeats a difference, impossible.

## The cyclic obstruction

So both graphs are 23-cycles. Number the points modulo 23 and choose the line through 0 and 2. Checking 5-sets containing 0 and 2 with no consecutive pair or repeated directed difference gives, up to reflection, D = {0,2,6,15,18}. All translates occur.

Every word avoiding ∞ must meet each translate in at most two points. Count, with multiplicity, the triples it contains from all translates of {0,1,r} for

    r = 4,5,6,7,7,7,9,11,12,16,19,20,21,21

and of {0,2,12} and {0,4,18}. Every such word scores at least six. To check this, rotate a point to 0 (the score is unchanged), then enumerate the five remaining points in increasing order. A bit table indexed by 23(b−a)+(c−a), differences reduced mod 23, rejects forbidden triples (a,b,c) at each prefix. For each set bit Lean checks distinctness and a witness t with t,t+(b−a),t+(c−a) in D. `CyclicLink.Weighted.packed85` in `Cycle86` checks the enumeration in the kernel. Since each triple occurs in at most one word, at most ⌊23·16/6⌋ = 61 words avoid ∞, giving at most 23+61 = 84 total if a point of degree 23 exists.

## A grid on 23 points

Thus every degree is at most 22. Take a subcode of size 85. Counting incidences gives a point ∞ with degree 22, since 85·6 > 24·21. Its link now has 22 lines on 23 points. At most five points are low (degree below 5) since the total deficit from degree 5 is 5. Call two points apart if they share no line. A point of degree 5 is apart from two others. There are at least 36 ordered apart pairs starting from a degree-5 point, of which at most 2·5 + 4·5 = 30 end at low points. Choose two degree-5 points x,y apart.

Take the five lines on x for rows, and the five on y for columns. Apart from x,y these each cover 20 of the remaining 21 points. Thus 20 or 19 cells in the 5-by-5 grid are occupied (by one point each). With 20 occupied there is one extra point outside the grid, and the empty cells form a permutation. With 19 occupied there are two extra points, one only on a row and one only on a column. The empty cells have degree sequence 2,1,1,1,1 on both sides, so the only distinction is whether the row and column of degree 2 meet in an empty cell. This gives three grids up to relabeling.

Each remaining line avoids x,y and meets each row and column in at most one point. The kernel checks the lists of candidates and searches for sets of twelve, with adjacency meaning intersection size ≤1. The search branches on including or excluding the least available index; including restricts future choices to its neighbors. Prune by the number of available candidates and the degree bounds on extra points: at most five lines through the single outside point in the first grid, or four further lines on either of the two extra points in the others. The three lists of possible completions have 150, 204 and 68 entries. Every listed completion has an explicit relabeling to one of five 22-line systems (`Model24`).

## Covering the arcs

The 63 remaining words are 6-arcs: they meet each line in at most two points. Their point multiplicities are at most 22 minus the link degrees, their pair multiplicities at most 5 minus link pair multiplicities, and their triple multiplicities at most 1. For each model, enumerate the arcs by extending subsets while excluding points that would complete a triple on a line. Include additional constraints from sets Q of arcs, with capacity k if Q contains no k+1 mutually compatible arcs. Here k ranges from 1 to 4. To find these inequalities, repeatedly solve the LP relaxation. On arcs containing each fixed pair, look for maximum-weight cliques of incompatible arcs (k = 1), and also try adding arcs greedily, in order of perturbed LP weight, rejecting any addition creating k+1 mutually compatible members. The kernel verifies each capacity independently by searching for compatible subsets. Add violated constraints and repeat.

Place nonnegative integer weights on subsets of size one to three and on these additional constraints. The kernel checks that each arc receives total weight at least a scale D = 1,000,000 from subsets it contains and constraints Q it belongs to, whereas the sum of weights times their respective capacities is strictly less than 63D. Thus there cannot be 63 arcs. For the most expensive model, the 395 set constraints (140, 40, 115, 100 of capacities 1, 2, 3, 4 respectively) are checked in 28 separate batches. To shrink the dual, we re-solved with an objective favouring smaller support and less costly constraints using reweighted linear penalties, then removed arc occurrences where coverage was redundant. Guard masks and trees allow skipping groups of terms that cannot contribute; undercounting coverage is safe.

## Build

With Lean and Mathlib as for CWBounds, compile the modules in `bounds/lean` in this order (`lean -j1 -o X.olean X.lean` with the directory in LEAN_PATH):

    CWBounds Check23 Grid23 Cycle24 Cycle86 Link23 Gauss23 Bound23 ArcMask23 Rook24
    Reduce24 Arc85 Reduce85 Lay24 Hole24 Pencil24 Match24 HH24 Norm24 Reindex85
    Model24 CandDefs24 Sol24 Map24 Iso24 ArcLP23 LP24 DualSplit24 Arc86 Cut86 Cut85
    DualSplit85 Table85 Bit24 Adj86 Fast86 Fast85 Batch85_0 Batch85_1 Batch85_2
    Batch85_3 Batch85_4 Batch85_5 Batch85_6 Batch85_7 Batch85_8 Batch85_9 Batch85_10
    Batch85_11 Batch85_12 Batch85_13 Batch85_14 Batch85_15 Batch85_16 Batch85_17
    Batch85_18 Batch85_19 Batch85_20 Batch85_21 Batch85_22 Batch85_23 Batch85_24
    Batch85_25 Batch85_26 Batch85_27 Ok85 ArcData24 AC24 ArcTest240 ArcTest241
    ArcTest242 ArcTest243 ArcTest244 ArcCheck24 ArcScan85 Dual85_0 Dual85_1 Dual85_2
    Dual85_3 Dual85_4 Dual85 Search24 Prep24 Lit24 Root24 LeftTree024 MidTree024
    Tree024 LeftTree124 MidTree124 Tree124 LeftTree224 MidTree224 Tree224 Cand24
    Clique24 DFS24

Then compile `solution.lean` in this directory. Allow tens of minutes and at least 24 GB RAM; in particular, the `Tree` and `Batch` modules require large kernel evaluations. Only the standard three axioms are used.
