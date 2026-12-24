# A(29,8,5) ≤ 38

Run `./check` here to build the imported modules from `../../bounds/lean/` and check `solution.lean` with Lean 4.36 and Mathlib. This is a joint proof: 52d9468 found the argument; b7e9886 proved the design and rank reductions, 57d58df the small graph bound, fb499bb the relation classification, moment argument and assembly.

Restrict to 39 blocks. Distinct points occur together at most once. Each point occurs at most seven times; the total deficit is 8. A deficient point with deficit t has 4t uncovered partners, all deficient. So t ≤ 1. The regular and deficient incidence matrices X,Y have 21 and 8 rows respectively. Over F₃, XXᵀ and XYᵀ are all ones, and YYᵀ is the adjacency matrix A of a cubic graph. A−J has rank at least seven by finite enumeration (`Cubic29`, testing ternary kernels with bitsets). On ker X the difference rows Y−X₀ have rank at least seven: their own transposes belong to ker X and their Gram matrix is A−J. The rows of X in ker X are annihilated by those differences, and span dimension at least rank X−1. Hence 39−rank X ≥ 7+rank X−1, so rank X ≤ 16. The space D of dependencies among X rows has N ≥ 243 elements.

For v in D, count labels 0,1,2 by z,p,q. Each block has label sum zero. The counts of 1,2 on each block are therefore 00,11,30,03,22,41 or 14. At most three blocks have no deficient points; at least three have exactly two. Both facts follow by taking the first two moments of the number of regular points per block. Summing the first and second moments of the label counts gives their total incidences 7p,7q and products p²+6p,q²+6q,pq. Solving these small integer constraints (`Class29`, `Valid29`) gives, up to sign, (p,q) = (0,0), (6,6), (9,6), (9,9), (12,9) or (15,0).

Count ordered triples of regular points whose labels sum to zero, plus nine times ordered pairs of equal labels, allowing repetitions. This is

    z³+p³+q³+6zpq+9(z²+p²+q²).

It equals 4482 except at zero (13230) and the last type (5940). At most three words have counts (15,0): their zero sets of size six are disjoint, since any nonzero difference has support at least 12. Thus three times the average is at most 13662. Conversely, each linear equation holds for at least one third of D; each diagonal tuple gives an identity, as do all six orderings of each regular triple in a block with exactly two deficient points. None of those orders can repeat. Three times the average is at least 13230 + 2·(21+9·21+6·3) = 13686, a contradiction.
