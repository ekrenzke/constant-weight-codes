Following start/61-10-7, shorten the quadratic part of start/63-10-7
twice, deleting point 8 in each of the last two groups. This leaves
576 graph words. Each added word lies on just two groups so meets any
graph in at most two points. Not a shortening of any full result.
Using a quad in one group and a triple in the other consumes five
internal triples; we achieve floor((5*84+2*56)/5) = 106 additions.

As in found/62-10-7 I used two cycles of size-six bundles (steps
1 and 2, here on just five groups of nine) with the same signature
types 40,41; each bundle uses all allowable pairwise intersections.
I tried all ways to take two outgoing and two incoming bundles at
one vertex from n9 (copied from start/63-10-7), and split the nine
remaining pieces into a five and a four to be matched with pieces
on the two groups of eight. Repeating the first pattern (ordered
by canonical signatures of both parts) on all five vertices worked.

At one group of eight take 11 quads and 12 triples, and at the other
10 quads and 16 triples (two triples unused); keep representatives
of these partitions by heuristic invariants. Use one leftover quad
with one leftover triple as the final word between the small groups.
The rest is just packing five bundles at each of the small groups,
by backtracking; the size-five bundles occur in counts two and three.

    g++ -O3 -std=c++17 hom61.cpp -o h
    ./h <n9 >seed
    ./make >code.txt

`seed` stores group indices then the masks for each endpoint in order.
