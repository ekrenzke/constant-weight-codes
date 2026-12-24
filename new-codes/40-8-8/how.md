Use two copies of the projective line of size 20, with PSL(2,19) acting
**diagonally**. Choose seven orbits, lengths 1710, 1140, 855, 570, 570,
285, 285, totalling 5415 words. All have four entries in each copy
except the two 570-orbits which split as 6+2 and 2+6. `make` regenerates
them from representatives stored as 40-bit masks. The generators on both
copies are x ↦ x+1 and x ↦ −1/x, with index 19 for infinity on each.

The idea came from trying to explain other good group-based packings in
this table. I'd found 2739 at length 36 from three copies of the
12-point projective line and tried varying prime powers and numbers of
copies. Two copies over F19 worked particularly well. Other approaches
(e.g. 2739 plus four positions, retaining some symmetry) looked much
less promising.

Search: `c++ -std=c++17 -O3 search.cpp -o search; ./search 10 <group.txt`.
Enumerate 8-subsets up to symmetry via initial 4-sets (rule out those
containing an earlier 4-set orbit), keeping orbits that are codes. For
these parameters there are just 41. Make a compatibility graph by
indexing these by orbits of their 5-subsets. Find a maximum-weight
clique (weight = number of words in each orbit); DFS prioritizes heavy
vertices, pruning by greedy coloring. The argument 10 is a CPU second
limit for clique search, generous for this small instance.
