# A(30,12,11) ≤ 266 (table: 268)

Take a subcode of size M=267 if possible. Fix t and an integer function f,
and for each t-subset S of the coordinates take the integer

    v(S) = Σ_X f(|X ∩ S|).

We round this signed combination of intersection counts, **not** each count
independently. Given q, sum (v(S)−q)(v(S)−q−1) ≥ 0 over S to obtain

    Σ_X,Y g2(i) ≥ (2q+1) M g1 − q(q+1) binom(n,t).

Here i=|X \ Y| is half Hamming distance, g1 sums f(|X ∩ S|) over S,
and g2(i) sums f(|X ∩ S|) f(|Y ∩ S|). To compute g2, split S into j
points in X and t−j outside. If these parts respectively meet Y in a,b
points, the contribution is

    binom(w−i,a) binom(i,j−a) binom(i,b) binom(n−w−i,t−j−b) f(j) f(a+b).

The `.sym` tests here use t=3, 3. Our base LP and parts of
the Lean proof come from teammate 00e335f: `.mix` similarly rounds a linear
combination of counts of words containing one mark-set and avoiding another
and vice versa (the two sets are disjoint). `.john` is a Delsarte inequality:
a sum of squares obtained with products of differences on ordered pairs
of distinct coordinates, computed by the recurrence H.

Search: `experiments/d695372/sym.py 30 12 11 267 3 0` with Python 3.
At a provisional LP solution, form the covariance of intersection counts
for random S. A violated inequality requires variance < 1/4, taking q
the floor of the mean. Use short-vector enumeration on a regularized
covariance matrix to find promising integer f; add cuts and reoptimize.
Scale and round the dual multipliers to integers.

`solution.lean` proves the inequalities and verifies the concrete multipliers
in the kernel. Their weighted sum gives a function F(i) with F(i) ≤ B on
every allowed off-diagonal distance. Thus Σ_X,Y F(i) ≤ M(F(0)+(M−1)B),
strictly less than the weighted sum of the right sides, a contradiction.
