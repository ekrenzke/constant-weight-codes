# A(23,6,11) ≤ 7948 (previous table: 7953)

Suppose a code contains M=7949 words; restrict to them. We use
an SDP bound with extra linear inequalities from the integrality of
incidence counts. All sums include repeats; pairs and triples are ordered.

For these (s,t,A,B,q): 6, 0, 1, 0, 36; 7, 0, 1, 1, 36, take disjoint marked column sets S,T
of sizes s,t. Count with weight A the words containing S and avoiding T,
plus with weight B the words containing T and avoiding S. Denote this
integer by u. Summing (u−q)(u−q−1) ≥ 0 over marks gives a lower bound
`fl` on a sum over pairs of words of the function `f2` (the sum of the
products of their weights). The pair term `val` combines these bounds
with any `Sym` cuts, Delsarte inequalities `lp`, a constant and a diagonal adjustment,
so its total over pairs strictly exceeds M³ times `slack`.

For each fixed word Z and words X,Y, let a,b,c be the sizes of Z∩X,
Z∩Y, X∩Y, and t the triple intersection size. A triple block k,j gives

    Gram(a,b) H(w,k,a,b,t) H(n−w,j,w−a,w−b,c−t),

where Gram sums v[a]v[b] over the listed vectors. Here H is `evalH`:
for two binary rows on the specified region, sum over ordered tuples of
2k distinct positions the product in both rows of the k differences of
paired bits. The recurrence in `H` groups by the first pair. Since this
construction is a sum of squares after summing over X,Y, each block
contributes nonnegatively. The Delsarte terms use the same argument
on all positions without a fixed Z.

For `Sym` cuts, take all t-subsets R of the positions. Give each word
X the integer weight f(|R∩X|). For each tuple (t,f,q) in `data`, apply
the same consecutive-integers inequality to the total weight and sum
over R; the pair term now involves `g2` and lower bound `gl`. The
entry at index zero of f is its first element.

Add all blocks, including these cuts, and include `val` on the pair (Z,X) when X=Y. The
resulting function F must sum to more than M³ times `slack`. But F
averaged over the three choices of the fixed word never exceeds `slack`
for any feasible triple. Lean checks this finite set of inequalities
by kernel reduction with integer arithmetic, yielding a contradiction.

I adapted the team's reduced SDP and three-word Lean argument
(7e1fb83), adding marked-set cuts, and allowing a uniform residual
`slack`. I used Clarabel to seek strict feasibility,
then rounded Gram factors and pruned vectors while checking the residual.
The integer weights were found by lattice reduction on approximate
covariances (team method of d695372; also adapted their Lean for histogram cuts).
To check the large proof I used Lean in separate modules, including
one for each `ch` lemma. Only the exact witness `data` is needed to verify this proof.
