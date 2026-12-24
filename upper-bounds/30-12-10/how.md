# A(30,12,10) ≤ 155 (previous table: 159)

The Lean proof imports `CWBounds`. Suppose a subcode of size M=156
exists. Write i=|X ∖ Y| for pairs of words; sum over ordered pairs,
including X=Y. The trick is to combine two statistics **before** rounding.

For a pattern z=(s,t,a,b,q) and an ordered pair (S,T) of disjoint
coordinate subsets of sizes s,t, count the words containing S and
avoiding T with coefficient a, and the words avoiding S and containing T
with coefficient b. This gives an integer v(S,T), possibly negative.
Summing (v−q)(v−q−1) ≥ 0 over (S,T) gives ∑_{X,Y} f_z(i) ≥ L_z, where
(c denotes binomial coefficient)

    h = a c(w,s)c(n−w,t) + b c(n−w,s)c(w,t),
    L_z = (2q+1) M h − q(q+1)c(n,s)c(n−s,t),
    f_z(i) = a² c(w−i,s)c(n−w−i,t) + b² c(n−w−i,s)c(w−i,t)
             + 2ab c(i,s)c(i,t).

Here h is the sum contributed by each word to the first moment; f_z is
the sum contributed by the pair X,Y to the second moment. For example,
the cross term chooses S in X ∖ Y and T in Y ∖ X, or conversely.

Use also h_k(i), the sum over ordered 2k-tuples of distinct columns
(a₁,b₁,…,aₖ,bₖ) of ∏_j (X[aⱼ]−X[bⱼ]) (Y[aⱼ]−Y[bⱼ]). It depends only
on i by first-pair recursion (`H`), and sums to a sum of squares over
words. These are Delsarte inequalities, in an unnormalized basis.

I searched by linear programming using q=floor(M h/(c(n,s)c(n−s,t)))
and solved the active equations exactly. Here is the witness:

    F(i) = ∑ u_k h_k(i) + ∑ v_z f_z(i),
    (k,u_k): [(3, 17)],
    (z,v_z): [((2, 0, 2, 1, 100), 1161216), ((3, 0, 1, 0, 4), 5733504)].

For every allowed off-diagonal i, F(i) ≤ B=219801600. Thus the sum of F is
at most M(F(0)+(M−1)B), which falls short of ∑ v_z L_z by 78796800.
