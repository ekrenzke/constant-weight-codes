Brouwer's orthogonal-array approach: 512 quadratic graphs on seven groups
of eight. Each addition uses four points from one group and three from
another, so meets a graph at most twice. It uses five internal triples,
so the 392 available allow at most 78 additions. Here all but two
triples are used. No shortening.

At six vertices use eleven quads and twelve triples each, at the last
twelve quads and six triples. Trying two quads each way on every edge
of the first six failed. Instead allow even four quads one way. On a
four-word edge each point must occur once or twice and each pair of
words meet twice (28 incidences on 16 points). Match halves by their
pair intersections, which must sum to two. On the seventh group use
the affine planes in binary 3-space minus two complementary planes,
plus faces of those two.

Run `g++ -O3 g56.cpp && ./a.out >g56o 2>grev; python3 find.py >split`.
The first program enumerates local partitions, retaining representatives
by intersection statistics. The second balances opposite types and checks
that they fit the complete graph. Each line of split gives the types,
then the six local bundles of point masks. `./make` pairs the bundles,
permutes within them and solves for the seventh group by backtracking.
