Start/63-10-7's GF(9) quadratic array supplies 729 words. Every added
word consists of a triple in one of the seven groups and a quadruple in
another. It meets any quadratic word in at most two points. To get 117
additions we must cover 585 of 588 internal triples. More additions on
pairs of groups alone aren't possible (at least five internal triples
each), and using any three groups would conflict with a quadratic.

I switched the arrangement of the size-six edges (pairs of groups
with six additions) away from two cycles. Take a center joined to six
outer groups; on those six, also use the triangular prism, the
complement of the six-cycle. Assign six words each to all fifteen of
these edges. Fill in the remaining cycle by alternating five and four.
This gives degree 36 at the center and 33 elsewhere. At the center use
16 quads and 20 triples. Elsewhere use the 17 quads and 16 triples from
start/63-10-7/n9, except in one group replace a quad by one of its
triples. No shortening or extension of a code of another length.

The key pruning: on a six-edge there are 42 incidences in 18 points, so
there are at least 30 intersections counted with multiplicity. Hence all
pairwise intersections are two, and each point occurs twice or three
times. A half-edge bundle consequently matches another exactly when the
signatures (sizes, pair intersections, up to permutation) are
complementary. gen.hpp enumerates bundles and out.hpp enumerates center
choices and local sets of four size-six bundles at outer vertices.
prism.hpp matches signatures globally by joining the two triangles on
opposite-edge types. Finally solve63.cpp repeatedly samples a consistent
set of these signatures and corresponding local bundles, then searches
for an alternating cycle in the remaining pieces.

The input consists of n9 followed by three center partitions (generated
by `g++ -O3 parts9.cpp && ./a.out 16`, keeping representatives by a
pair-multiplicity invariant). Re-run my search with g++/libstdc++:

    g++ -std=c++17 -O3 solve63.cpp -o solve
    ./solve <input >seed
    ./make >code.txt

The seed gives group indices then all masks on one side of the edge
followed by corresponding masks on the other side.
