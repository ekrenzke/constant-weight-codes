# A(27,8,13) ≤ 11896 (table: 11897)

Suppose a code contains M=11897 words; restrict to them. Use an SDP
bound with extra constraints based on sets of columns at distance
at least d/2 from every codeword. All sums include repeats; pairs and triples are ordered.

For (s,r,A,B,q) = (6, 0, 1, -1, -52); (6, 1, 1, 1, 120), take disjoint marked column sets S,R
of sizes s,r. Count with weight A the words containing S and avoiding R,
plus with weight B the words containing R and avoiding S. Denote this
integer by u. Summing (u−q)(u−q−1) ≥ 0 over marks gives a lower bound
`fl` on a sum over pairs of words of the function `f2` (the sum of the
products of their weights). The pair term `val` combines these bounds
with Delsarte inequalities `lp`, a constant and a diagonal adjustment,
so its total over pairs strictly exceeds M³ times `slack`.

For each fixed word Z and words X,Y, let a,b,c be the sizes of Z∩X,
Z∩Y, X∩Y, and t the triple intersection size. A triple block k,j gives

    Gram(a,b) H(w,k,a,b,t) H(n−w,j,w−a,w−b,c−t),

where Gram sums v[a]v[b] over the listed vectors. Here H is `evalH`:
for two binary rows on the specified region, sum over ordered tuples of
2k distinct positions the product in both rows of the k differences of
paired bits. The recurrence in `H` groups by the first pair. After
summing over X,Y this is a sum of squares. The Delsarte terms use the
same argument on all positions without a fixed Z.

For each `Hole` block j:L = 13: 11,12,13, take j-subsets J of the n
positions. Let L begin at r. Then l=|J∩Z| lies in L iff J is at
Hamming distance at most d/2 from codeword Z; it is exactly d/2
away when l=r. Let q be the minimum of ⌊j/(j−r)⌋ and
⌊(n−j)/(w−r)⌋ (ignoring zero denominators). The weight W(J)
starts at q; subtract 1 for each codeword exactly d/2 away and q
for each codeword strictly closer. This is nonnegative: any word
closer excludes all other words from the ball by the triangle
inequality, and if there are several exactly d/2 away then their
sets of differences from J are disjoint, so they consume disjoint
sets of j−r positions inside J and w−r outside J. Thus the following is
nonnegative for every vector v with its degrees k,l in the block,
for each choice of k paired differences in J and l more outside J
(using distinct positions within each region). Let p(X) be the
product of the selected differences on X.

    ∑_J W(J) (∑_X p(X)v[|J∩X|])².

Sum also over the paired differences, giving the two H factors as
in the triple blocks but with base set J instead of Z. This is the
harmonic extension of the uncovered-set inequality (k=l=0).
The contribution without covers is `farPair` on pairs; the subtracted
part is `near` on triples. To evaluate these functions using only
the intersection sizes, `both` sums over choices of a given number
of positions, tracking their overlaps with X, Y and X∩Y by splitting the
positions according to membership in X and then Y. For a cover, apply
this twice: once to positions removed from Z and once to positions
added to form J. The idea extends marking t-subsets that aren't
contained in a codeword to marking subsets outside Hamming balls.

Add all blocks and include the pair terms on (Z,X) when X=Y. Also
add e[c] − M·[X=Y]·e[a] for vector e=`ee`, which sums to zero.
The resulting function F must sum to more than M³ times `slack`. But
F averaged over the three choices of the fixed word never exceeds
`slack` for any feasible triple. Lean checks the finite set of inequalities
by kernel reduction with integer arithmetic, yielding a contradiction.

I adapted our team's reduced SDP and three-word Lean argument (7e1fb83),
adding marked-set cuts and allowing a uniform residual `slack`. I used
Clarabel to seek strict feasibility, then rounded Gram factors and pruned
vectors while checking the residual. Only the exact witness `data` is
needed to verify this proof.
