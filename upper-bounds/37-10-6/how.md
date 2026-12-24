# A(37,10,6) ≤ 42

The proof is in `solution.lean` (import `CWBounds` from `bounds/lean`). Here is the argument. The main trick is to study the graph of *disjoint* pairs of blocks, first locally and then via an incidence determinant. Point and pair counts alone leave room for 43.

Suppose there are at least 43 blocks (6-sets) on 37 points with intersections at most one. A point occurs at most 7 times, so there are exactly 43 blocks; since 43·6 = 37·7 − 1, a unique point x occurs six times and the rest seven times each.

The leave L joins distinct points which do not occur together. It has degree 6 at x and 1 elsewhere; write H for the six neighbors of x and F for the 30 points left, paired off by a matching M in L. Call the six blocks through x the X-blocks. They partition F into groups of size five. Write a = [x ∈ A] and k(A) = |A ∩ H|, similarly b for B, and let m(A,B) count leave edges from A to B.

## Local structure

Let D be adjacency by disjointness, N(A) its neighborhood and c(A,B) the number of common neighbors. The following formulas come from multiplying out

* D(A,B) = 1 + 5[A=B] − |A ∩ B|,
* point codegree(i,j) = 1 + (6 − [i=x])[i=j] − L(i,j), including the diagonal.

In fact |N(A)| = 6 + a, the number of occurrences of i in N(A) equals (1 − [i=x])(1 − [i ∈ A]) + |A ∩ L(i)|, and for distinct A,B,

    c(A,B) = 5 + a + b − ab − 4|A ∩ B| − m(A,B).

Thus there are k = k(A) X-blocks in N(A), and for i in F ∩ A its mate occurs twice in N(A). If a = 0, summing m(A,B) over B in N(A) therefore gives 2(6−k)+k². If a = 1, the sum is 2·5 + 2·6 = 22, since each point of H occurs twice in N(A). Hence the degree sum of D induced on N(A), i.e. the sum of c(A,B) over those B, equals

    18 + 3k − k²    if a = 0,
    20              if a = 1.

Consider a non-X block A with k = 0. Intersecting members of N(A) have at most one common neighbor since none is an X-block. Therefore D on N(A) is a union of cliques: a path of length two with nonadjacent endpoints would give two common neighbors including A. But a union of cliques on six vertices cannot have degree sum 18. Indeed with largest size ≤4 the maximum is 4·3 + 2 = 14, and with size ≥5 it is at least 20. Hence k ≥ 1 on all non-X blocks.

Next take k = 1. There is one X-block in N(A), but it has m ≥ 1 with every non-X block (which meets H). So again intersecting members have at most one common neighbor. This time the clique sizes must be 5 and 1, since the degree sum is 20. In particular c(A,B) is 0 or 4 for each B in N(A).

## Forced blocks

Over the 37 non-X blocks, ∑k = 42 and ∑k(k−1) = 30 (every pair of H occurs). Thus ∑(6−k)(k−1) = 0, so H itself occurs as a block and all others have k = 1.

For any X-block T, N(T) consists of H, with c(T,H) = 0, and six k = 1 blocks. As c on the latter takes only values 0 or 4 with sum 20, one of these blocks E(T) has c(T,E(T)) = 0. Hence m(T,E(T)) = 6, so E(T) contains one point of H and all five mates of T's group. These six E(T) are distinct. Each E(T) meets every other X-block exactly once because it has five points of F and can meet any such block at most once.

## Determinant obstruction

Take rows indexed by F. Let U be the 30×6 incidence matrix of the X-blocks, V that of E(T), and W the 30×30 incidence matrix of the remaining blocks other than H. With M also denoting the permutation matrix of the matching, V = MU. We have

    UᵀU = VᵀV = 5I,     UᵀV = VᵀU = J − I,
    WWᵀ = 6I + J − M − UUᵀ − VVᵀ,

where J denotes all ones. Now work modulo 3. Put A = U + V and B = U − V. Then AᵀA = −I − J, BᵀB = J, AᵀB = 0. Also MA = A, MB = −B; row and column sums give AAᵀJ = −J, BBᵀJ = 0. Consequently

    WWᵀ = J − M + AAᵀ + BBᵀ = (−M)(I − AAᵀ)(I + BBᵀ)(I + J).

The determinant of −M is −1 (15 transpositions). The last three factors have determinant 1: use det(I+PQ) = det(I+QP), reducing the middle two to −I+J and I+J of size 6, and the same identity for rank one gives det(I±J) = 1 for dimensions divisible by 3. This contradicts −1 being a nonsquare modulo 3.
