# A gap in triple packing sizes

Prove A(62,10,7) ≤ 1077, using n=62, k=5, w=7, r=12, m=122.

For the weight w=k+2 and distance 2k, different blocks intersect in at most two points; thus every triple occurs at most once. These parameters satisfy n−2=rk and (n−1)r=m(k+1). Give a pair ij deficit e(ij) = r minus its multiplicity. This is nonnegative: there are k e(ij) uncovered triples on ij. Give point i deficit d(i) = m minus its number of blocks. Then ∑_{j ≠ i} e(ij) = (k+1)d(i) by counting pairs through i, so d(i) ≥ 0. Put D=∑ d(i)=nm−w·(#blocks).

In the graph of pairs of positive deficit, let S consist of points with positive d; call those with d=1 low, and the rest of S high. Each edge ij has ≥ k e(ij) common neighbors from uncovered triples. In particular a low vertex has only simple edges (e=1), degree k+1, and closed neighborhood a clique of size w; all triples through this vertex and two other vertices in that clique are uncovered. Adjacent low vertices have identical closed neighborhoods. High vertices have degree ≥ 2k+1 (whether all their edges are simple or not).

Assume D ≤ 3k+4. An edge with e ≥ 3 gives ≥ 3k common neighbors, with both endpoints having d ≥ 3 (degree ≥ 3k+1 > 2k+2), impossible. Thus e(ij) ≤ d(j) for every pair, giving (k+1)d(i) ≤ D−d(i), so d(i) ≤ 2.

If there are no high vertices, S splits into cliques of size w, so w divides D. Otherwise:

* Every high i is adjacent to every low j. If not, i together with its neighbors accounts for at least 2+(2k+1) units of D, and the closed neighborhood of j for w more: any overlap is at high vertices other than i, since low neighbors of j have the same closed neighborhood as j. This would require D ≥ 3k+5.
* Hence |S| ≥ 2k+2 by the degree bound, and there is a low vertex since D < 2|S|. Its degree k+1 bounds the number of high vertices, so there are at least k+1 low vertices. For any pair of high vertices, each low vertex gives an uncovered triple containing both. Thus their pair deficit is 2.
* Consequently for a high point i we have e(ij)=d(j) for every j ≠ i. This forces D=2+2(k+1)=2w.

Thus w divides D whenever D ≤ 3k+4. But nm is not divisible by w, and these parameters have nm mod w at most k. This excludes the top three Johnson sizes, giving the bound. The argument comes from analyzing the uncovered triples when Johnson's nested counts have two exact divisions and one inexact division. `solution.lean` proves it from `CWBounds`.

For A(63,10,8), apply Johnson to this bound: count all point-block incidences, deleting the fixed point in each row to get an instance at (62,10,7). Thus at most ⌊63·1077/8⌋ = 8481 blocks.
