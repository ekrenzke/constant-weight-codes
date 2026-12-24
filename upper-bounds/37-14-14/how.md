# A(37,14,14) ≤ 1580

Three-point semidefinite bound plus integer score cuts. Assume a subcode of size 1581. Use the product Johnson scheme for triples (Z,X,Y) of its words with Z distinguished, i.e. coordinates split inside and outside Z. Each PSD dual block is a list of integer vectors for a sum of squares; the product Hahn factors follow by summing over disjoint ordered pairs of coordinates, as in 7e1fb83’s Lean proof. Check the weighted sum against the target on every feasible triple type, averaged over permutations. Lean performs the final arithmetic by kernel reduction.

New ingredient: for S inside Z and T outside, take an arbitrary signed integer score v(a,i,j) on words X, where a,i,j are intersection sizes with Z,S,T. Set L to the sum of these scores over X. Then (L−q)(L−q−1) ≥ 0 for integer q. Sum over all markers S,T of given sizes and all Z. The result is linear in triple counts: split each half of the coordinates into four cells by membership in X,Y to count marker choices. Scores here are packed in fixed-width digits (zero on X=Z).

Additional free multipliers e(a) use exact marginals: the sum over Y of the triple counts for each fixed |Z ∩ X| = a is the corresponding pair count times the size of the assumed subcode.

Search: `experiments/d695372/st.py` and `ecert.py`, based on 7e1fb83's three-point solver. At a candidate primal, seek low-variance integer linear combinations of the marked shell counts by lattice reduction, separate, re-solve, then prune and round a dual with slack. Only `solution.lean` is needed to verify the bound.
