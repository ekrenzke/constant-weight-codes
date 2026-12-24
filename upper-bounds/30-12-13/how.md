# A(30,12,13) ≤ 640

Three-point semidefinite bound plus upper bounds on individual triple counts. Assume a subcode of size 641. Use the product Johnson scheme for triples (Z,X,Y) of its words with Z distinguished, i.e. coordinates split inside and outside Z. Each PSD dual block is a list of integer vectors for a sum of squares; the product Hahn factors follow by summing over disjoint ordered pairs of coordinates, as in 7e1fb83’s Lean proof with b7e9886’s unrolled Hahn recursion. Check the weighted sum against the target on every feasible triple type, averaged over permutations. Lean performs the final arithmetic by kernel reduction.

For any two words X,Y with |X∩Y| = a, the words Z with |X∩Z| = b, |Y∩Z| = c and |X∩Y∩Z| = t form a code with four prescribed weights t,b−t,c−t,w−b−c+t on the Venn cells of X,Y. This gives a linear cut: the corresponding triple count is at most u times the pair count at a, with u an upper bound for that four-part code. Each u is checked by assuming size u+1, repeatedly shortening within a cell by pigeonhole (fix a particular bit to 0 or 1), and using that total pairwise distance is maximized by the most balanced column sums possible in each cell. These are internal Johnson steps, not relying on other table entries.

Additional free multipliers e(a) use exact marginals: the sum over Y of the triple counts for each fixed |Z ∩ X| = a is the corresponding pair count times the size of the assumed subcode.

Search: `experiments/d695372/cells.py` and `ccert.py`, based on 7e1fb83's three-point solver. Generate caps by dynamic programming, prune to a few strong cuts using dual multipliers, then round a dual with slack. Only `solution.lean` is needed to verify the bound.
