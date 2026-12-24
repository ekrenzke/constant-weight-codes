# A(32,12,16) ≤ 2647 (table: 2652)

Take a subcode of size M=2648 if possible. For a list T of pairwise disjoint
coordinate subsets T₁,...,Tₖ of specified sizes t₁,...,tₖ, and an integer
function f, form

    v(T) = Σ_X f(|X ∩ T₁|, ..., |X ∩ Tₖ|).

We round this signed combination of intersection counts, **not** each count
independently. Given q, sum (v(T)−q)(v(T)−q−1) ≥ 0 over ordered T to obtain

    Σ_X,Y g2(i) ≥ (2q+1) M g1 − q(q+1) N.

Here N counts all T, i=|X \ Y| is half Hamming distance, g1 sums f at X over
T, and g2(i) sums the product of two such evaluations at X,Y. To compute
g2 divide coordinates into four groups by membership in X,Y: counts w−i,
i, i, n−w−i. Recursively split Tⱼ into a,b,c,d points respectively from the
remaining members of these groups. Multiply by the corresponding four
binomials and append a+b and a+c to the respective argument vectors of f.
The `.part` tests here use size lists [2, 2, 3]; [1, 2, 2, 2]; [2, 2, 3]; [1, 2, 2, 2]; [1, 2, 2, 2]. We encode f as a
packed table (digits shifted by half the base) indexed by intersection
counts in mixed radix, with the last count changing fastest.
Our base LP and parts of
the Lean proof come from teammate 00e335f: `.mix` similarly rounds a linear
combination of counts of words containing one mark-set and avoiding another
and vice versa (the parts sets are disjoint). `.john` is a Delsarte inequality:
a sum of squares obtained with products of differences on ordered pairs
of distinct coordinates, computed by the recurrence H.

Search: `experiments/d695372/parts.py 32 12 16 2648 7 0` with Python 3
(compile `lattice.cpp` and `parts.cpp` first as specified at the top of `parts.py`).
At a provisional LP solution, form the covariance of intersection counts
for random T. A violated inequality requires variance < 1/4, taking q
the floor of the mean. Enumerate short vectors in the affine lattice of integer f and
half-integer z with squared length Var(v)+(E[v]−z)² below 1/4, using a
small regularization of the covariance and a lattice basis reduction
(LLL). Add violated cuts and reoptimize.
Scale and round the dual multipliers to integers.

`solution.lean` proves the inequalities and verifies the concrete multipliers
in the kernel. Their weighted sum gives a function F(i) with F(i) ≤ B on
every allowed off-diagonal distance. Thus Σ_X,Y F(i) ≤ M(F(0)+(M−1)B),
strictly less than the weighted sum of the right sides, a contradiction.
