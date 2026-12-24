Shorten the 512 GF(8) quadratic graphs in start/56-10-7 at point 7
of group 6, leaving 448. Rebuild all additions: as there, use only
pairs of groups. Each extra word contains at least five triples lying
within groups, giving at most floor((6*56+35)/5)=74 such words. So
take exactly one quad and one triple for each word, leaving just one
internal triple unused.

An edge (pair of groups) of size 8+8 with four words, or size 8+7
with three, forces all word intersections on the edge to be exactly
two and every point to occur once or twice: total multiplicity minus
number of points is already twice the number of pairs of words. Use
these saturated edges everywhere except on the triangle (4,5,6),
where edge sizes are 1 (45), 3 (46), 2 (56). This lets groups
0..3 use eleven quads and twelve triples each, groups 4 and 5 twelve
quads and eight or seven triples, and group 6 six quads and eleven
triples. The unused triple is in group 5.

Building on the local bundle idea of start/56-10-7, edge.cpp tries
representatives of quad packings (heuristic pair multiplicity invariant),
then partitions a packing plus leftover triples into the saturated
bundles and a remainder. It records signatures of bundles up to
permutation: sizes and pairwise intersections. In assemble.py, split
remainders at groups 4 and 5, match sizes and intersection signatures
using complementary signatures (summing to seven and two respectively),
then explicitly solve the graph matching. Pairs are screened in bulk
by total counts of complementary signatures, then edges are tested for
actual compatibility. From this directory:

    g++ -std=c++17 -O3 edge.cpp -o edge
    ./edge >edges 2>rev
    python3 assemble.py
    ./make >code.txt

The seed gives endpoints followed by side masks, first the masks for
one endpoint then those for the other in corresponding order. No full
code shortening. A direct shortening of the size-590 start code falls
short: it must lose 64 graphs and at least 7 additions (each point
has 21 triples locally, at most two omitted, at most three per addition).
In fact to lose only six would require covering at most 18 < 19 triples.
