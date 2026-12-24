# A(19,6,9) ≤ 786 (table: 789)

Take a subcode of size M=787 if possible. For disjoint coordinate marks
T and S of sizes t and s, and an integer function f, form

    v(T,S) = Σ_X f(|X ∩ T|, |X ∩ S|).

We round this signed combination of intersection counts, **not** each count
independently. Given q, sum (v(T,S)−q)(v(T,S)−q−1) ≥ 0 over T,S to obtain

    Σ_X,Y g2(i) ≥ (2q+1) M g1 − q(q+1) binom(n,t) binom(n−t,s).

Here i=|X \ Y| is half Hamming distance, g1 sums f(|X ∩ T|, |X ∩ S|) over
T,S, and g2(i) sums the product of two such evaluations at X,Y. To compute
g2 divide coordinates into four groups by membership in X,Y: counts w−i,
i, i, n−w−i. Split T into a,b,c,d points respectively from these groups;
then split S into j,k,l,r selected from the remaining points in each group.
Multiply the eight corresponding binomials by f(a+b,j+k) f(a+c,j+l) and
sum. The `.two` tests here use (s,t) = (9, 1); (7, 2); (8, 2).
`.sym` is the one-mark specialization (t=0). Our base LP and parts of
the Lean proof come from teammate 00e335f: `.mix` similarly rounds a linear
combination of counts of words containing one mark-set and avoiding another
and vice versa (the two sets are disjoint). `.john` is a Delsarte inequality:
a sum of squares obtained with products of differences on ordered pairs
of distinct coordinates, computed by the recurrence H.

Search: `experiments/d695372/two.py 19 6 9 787 2 0` with Python 3
(compile `lattice.cpp` and `two.cpp` first as specified at the top of `two.py`).
At a provisional LP solution, form the covariance of intersection counts
for random S,T. A violated inequality requires variance < 1/4, taking q
the floor of the mean. Enumerate short vectors in the affine lattice of integer f and
half-integer z with squared length Var(v)+(E[v]−z)² below 1/4, using a
small regularization of the covariance and a lattice basis reduction
(LLL). Add violated cuts and reoptimize.
Scale and round the dual multipliers to integers.

`solution.lean` proves the inequalities and verifies the concrete multipliers
in the kernel. Their weighted sum gives a function F(i) with F(i) ≤ B on
every allowed off-diagonal distance. Thus Σ_X,Y F(i) ≤ M(F(0)+(M−1)B),
strictly less than the weighted sum of the right sides, a contradiction.

For faster kernel checking the longer f tables are stored in a natural
number, packed in little-endian base 512 with digit f(i,j)+256 in position
i·(s+1)+j (here i counts membership in T and j in S).
