# A(50,12,7) = 56

56 is already the lower record. Here is our proof that 57 is impossible. Run `./check` here with Mathlib available. `solution.lean` combines the modules under `../../bounds/lean`, including kernel-checked finite enumeration in `NoArc50.lean`.

## The point matching

We start as for our 37-10-6 proof, changing the parameters (see `Reduce50.lean`). Distinct blocks meet in at most one point. Each point has degree at most 8, so 57 blocks would have degrees 8 except for one point x of degree 7. The graph of uncovered pairs consists of a 7-star at x with leaves H, and a perfect matching M on the remaining 42 points F. The seven blocks X through x partition F into groups of six.

Let N(A) be the blocks disjoint from A, a = [x ∈ A], k = |A ∩ H|, and similarly b for block B. Let c(A,B) count common disjoint neighbors and m(A,B) count uncovered pairs from A to B. Counting intersections gives |N(A)| = 7 + a, and for distinct A,B

    c(A,B) = 6 + a + b − ab − 5|A ∩ B| − m(A,B).

Indeed the disjointness matrix is J + 6I minus the block Gram matrix, whose square is obtained using point codegrees. Summing c(A,B) over B in N(A) gives 28 + 3k − k² for a = 0, and 30 for a = 1.

For a = k = 0, none of N(A) contains x. Two intersecting members therefore have at most one common neighbor by the formula. Thus disjointness on N(A) is a union of cliques (any two-step path must close since A is another common neighbor). A union of cliques on seven vertices cannot have degree sum 28: largest size ≤5 gives ≤22; size ≥6 gives ≥30. So every non-X block meets H. For a = 0, k = 1 there is exactly one X in N(A); the same clique argument works since every non-X block has m ≥ 1 with X. The degree sum 30 forces cliques of sizes 6 and 1, so c(A,B) is 5 or 0 there.

Over the 50 non-X blocks, ∑k = 56 and ∑k(k−1) = 42, yielding ∑(7−k)(k−1) = 0. Thus H occurs and all others have k = 1. For each X its neighborhood consists of H (with zero common neighbors) and seven k = 1 blocks. Their c values sum to 30 and are 5 or 0, so exactly one, E(X), has c = 0. This forces m(X,E(X)) = 7: E(X) contains the six mates of X's group, hence meets every other X once.

## The block matching

Let U,V,W be the binary incidence matrices on F of X, E(X) and the remaining 42 blocks after also removing H. Thus V = MU,

    UᵀU = VᵀV = 6I,   UᵀV = J − I,
    WWᵀ = J + 7I − M − UUᵀ − VVᵀ.

Instead of a determinant test as at 37 points, we recover a second matching on columns. Set P = J − WᵀU and Q = J − WᵀV. The identities give W row and column sums 6, P and Q binary with row sums 1 and the same pair products as U,V, and WP = J − U, WQ = J − V. Now

    M′ = J + 7I − PPᵀ − QQᵀ − WᵀW

is symmetric integral with row sums 1 and row squared norms 1, by expansion. Hence it is a permutation; it has zero diagonal, M′P = Q and WM′ = MW. See `PQ50.lean` and `Perm50.lean`.

## Seven short rows suffice

Index rows by the pair of positions of the ones in U,V, and columns similarly by P,Q (`Reindex50.lean`). Each ordered pair of distinct indices occurs once; both matchings reverse the pair. Each row ij is a set of six directed arcs forming a bijection from indices excluding i to indices excluding j, by WP and WQ. Row ji consists of the reversed arcs. Distinct rows intersect once unless they have a common first or common second index or are reverses, when they are disjoint, by WWᵀ. In particular an arc and its reverse never occur together in one row.

Try just 01,02,03,04,05,06,12. Encode arcs ab by bit 7a+b. Relabel to minimize the mask of 01; swapping any two labels among 2…6 cannot lower it, leaving just seven initial possibilities. Generate each other row by permutations of the six allowed targets, excluding overlaps with its reversal. For each choice filter later rows by both its intersection and that of its reverse (bitwise AND must be zero or a power of two as appropriate). No branch survives. `Arc50.lean` specifies the system and `NoArc50.lean` proves this enumeration exhaustive.

## A shorter determinant argument, and a family

Here is an alternative on paper; the checked Lean solution above does **not**
rely on it. In fact the first matching already suffices, over the rationals.
For weight `w ≥ 5` write `r = w(w−1)/2`. Then

    A(w²+1, 2w−2, w) ≤ w²+w

unless `w−1` is a square (when `r−w` is odd), or `w+1` is a square
(when `r−w` is even). This is a necessary condition only; we make no
claim of novelty for other parameters. At `w=7` it asks for 8 to be a
square. At `w=6` it asks for 5, giving another way to finish the
[37-point argument](../37-10-6/how.md).

To see why, suppose there are `w²+w+1` blocks. Point degrees are bounded
by `w+1`, with total deficit one. As above there is one deficient point x,
its w uncovered neighbors H, and a matching M on the other `2r` points F.
Use the same notation as above, with k still counting points of H. The
same disjointness matrix calculation gives `|N(A)|=w+a` and, for distinct
blocks,

    c(A,B) = w−1 + a + b − ab − (w−2)|A ∩ B| − m(A,B).

Indeed the point Gram matrix is `J+wI` minus the uncovered adjacency
matrix and the diagonal unit at x. When a=0 the k blocks of N(A) through
x contribute k to the sum of b. The sum of m over N(A) is `k²+2(w−k)`:
each H-point in A misses x, and each F-point misses a mate lying in two
blocks disjoint from A. Thus the degree sum on N(A) is
`w(w−3)+3k−k²`. When a=1 no neighbor contains x, and the sum of m is
`2w+2(w−1)` (each H-point and each mate of a point of A in F occurs
twice there), giving degree sum `(w−1)(w−2)`.

For a=k=0 the same clique argument applies: the largest clique has size
at most `w−2`, giving degree sum at most `(w−2)(w−3)+2 < w(w−3)`,
or at least `w−1`, giving at least `(w−1)(w−2) > w(w−3)`. So every
non-X block meets H. For a=0, k=1 the clique argument again applies,
and equality forces sizes `w−1,1`. Over non-X blocks the sums of 1, k,
`k(k−1)` are `w²+1`, `w(w+1)`, `w(w−1)`, respectively. Consequently
`∑(w−k)(k−1)=0`, forcing H and otherwise k=1. Each X has H and w other
neighbors; exactly one of those w has c=0, as the others have c=`w−2`
and their sum is `(w−1)(w−2)`. This gives E(X) as before and hence

    V = MU,   UᵀU = VᵀV = (w−1)I,   UᵀV = J−I,
    WWᵀ = J + wI − M − UUᵀ − VVᵀ,

with W square of order `2r`. Split the space into the two eigenspaces of
M, each of dimension r. On the all-ones vector `WWᵀ` has eigenvalue
`(w−1)²`. For any w-vector z of sum zero, `(U+V)z` and `(U−V)z` are in
the plus and minus spaces respectively, and `UUᵀ+VVᵀ` acts on them by
`w−2` and `w`. Both maps from z are injective, since the squared norms
are `2(w−2)` and `2w` times that of z. So `WWᵀ` acts as the identity
on both of these `(w−1)`-dimensional spaces. On the remaining orthogonal
complements it acts by `w−1` and `w+1`, respectively. Hence

    det(W)² = (w−1)² (w−1)^(r−w) (w+1)^(r−w+1).

Exactly one of the two final exponents is odd, proving the square condition.

For prime powers w where the obstruction applies this gives **equality**
in the displayed bound, since the `w²+w` affine lines on the points of
`GF(w)²` have size w and intersect in at most one point; append a zero
coordinate. Examples include every prime `w ≥ 7` congruent to 3 modulo 4,
and every power of two `w ≥ 16`: in both cases `r−w` is even. For the
primes, `w+1 = a²` would factor w as `(a−1)(a+1)` with both factors
larger than one. For the powers of two, those factors would have to be
powers of two differing by two, hence 2 and 4, giving w=8 instead.
