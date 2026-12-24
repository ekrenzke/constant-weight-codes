Fix a pair. Words containing it induce a (53,8,5) code, a packing of 5-subsets
covering each pair at most once. At most 13 blocks contain a given point; at
137 blocks the 53 deficits from 13 sum to 4. This is impossible because a
deficient point has at least 4 uncovered neighbours, all deficient themselves.
Thus the pair cap is 136, as in the table's bound for (53,8,5).

Hence each point has degree at most 54 × 136 / 6 = 1224, giving the table's
Johnson bound 9617. Equality would mean total deficit 55 × 1224 − 7 × 9617
= 1. Every pair therefore has a degree-1224 endpoint; by equality in the
first count every pair is full. This forces every point to be full, a
contradiction. The proof in solution.lean includes the pair cap calculation.
