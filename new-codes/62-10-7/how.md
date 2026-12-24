As at start/62-10-7, shorten the quadratic part of start/63-10-7
by deleting point 8 in the last group. This leaves 648 graph words.
Rebuild additions, each with a quad and a triple in different groups;
these meet every graph at most twice. Goal: use every internal triple
exactly once, for the maximum 112 additions using this approach.
This is not a full shortening of another result.

On the six groups of nine take two cycles of six-word edges (steps
1 and 2). Give each vertex degree 33: one opposite four with mixed
fives (i.e. five words between each endpoint and the group of eight),
two opposite fives with mixed fours. Each six-edge uses every pairwise
intersection to its limit by counting (see found/63-10-7); enumerate
complementary signatures in the n9 split from start/63-10-7. I found
exactly one feasible signature multiset of size four that's its own
complement (40 40 41 41). It occurs 72 ways. This lets us postpone
matching up six-edges completely: orient both cycles forwards, always
put type 40 on the outgoing side and 41 on the incoming, and permute
the words of each bundle to match.

Search the residues at pairs of opposite groups for opposite edges
and compatible mixed halves, deduplicate by pair-intersection type.
Enumerate partitions of the group of eight into 10 quads, 16 triples
(up to coarse invariants). Match the mixed halves there and find
an exact cover by the mixed parts of three opposite pairs.

    g++ -O3 -std=c++17 hom.cpp -o h
    ./h <n9 >seed
    ./make >code.txt

The seed stores group indices followed by masks on the first side,
then corresponding masks on the second side.
