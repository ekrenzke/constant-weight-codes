Same 2849-word parent as for length 55. Look for additions that hit
only a single word of the packing, translate that blocker back to
its orbit starter, and test pairs of the additions. Cyclic columns
failed, C4 x C2 succeeded. Compile with g++ -O3 -march=native;
./hit56 2 0 900 prints the base (eight masks after 100 27 2) to
stdout and two trades to stderr. make greedily repeats those trades
translated by the same group at every compatible opportunity.

Current construction: take 2401 cubic graphs (extended Reed–Solomon
on 7 symbols) plus 448 three-column words in eight orbits. Use Q8
on the columns and C7 rotating their values. Shorten this 2849-word
parent to length 56 and repack three-column words by tabu swaps:
try candidates with at most six blockers initially and at most two
left after shortening. C4 x C2 columns gave fewer words.
Compile with g++ -O3 -march=native. ./hit56 4 0 5000 gives the eight
parent masks after '1732 7 2'; save as ssq. ./slice56 4 5000 6 2 <ssq
prints improving records, each headed by length, non-graph count and
deletion mask. Use the '56 472' record. Seed: eight parent masks,
deletion mask, then masks to toggle. No changes to retained graphs.
