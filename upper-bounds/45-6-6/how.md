# A(44,6,5) ≤ 1310

Use n=44, k=3, w=5, r=14, m=149. The blocks form a packing of triples. For distinct i,j write
e(i,j)=r minus their pair count. Since n=3r+2 and no triple can repeat,
exactly 3e(i,j) triples on i,j are uncovered. Draw an edge when e is
positive: those 3e points are common neighbors. The weighted degree at i
is (n−1)r−4·row(i)=6+4(m−row(i)). It is 2 mod 4, hence positive, and
any positive edge forces degree at least four. So row(i) ≤ m. Summing,
the size we must exclude would have exactly one unit of total row deficit:
one high point z of weighted degree 10, all others low of degree 6. Every
edge touches a low point, so e≤1 by the common-neighbor condition.

Let H be the ten neighbors of z. On H the uncovered triples through z
induce a cubic graph (the link), a subgraph of our graph.

* Two nonadjacent vertices with a common low neighbor b have at least
  three common neighbors: b itself, and at least two of its four remaining
  neighbors since each endpoint needs at least three of them. Also a path
  x,b,c,y with low interior vertices forces endpoints at distance at most
  two. Otherwise N(x),N(y) are disjoint. At least three vertices are
  adjacent to both b,c; all but at most one of these must be adjacent to
  x, likewise y, impossible.
* There is no edge from H to a low vertex x outside H. Otherwise the
  radius-two ball about x contains z and has size at most 11: six low
  neighbors have at most two edges out apiece, and every distance-two
  vertex uses at least three. By the path fact there are no low-low edges
  crossing the ball boundary. Thus H splits into two nonempty parts, each
  closed under the cubic link, so both even and at least four. Take the
  part of size four. Each of its vertices has exactly two low neighbors
  outside H. Each such neighbor has at least three neighbors in that same
  part (apply the first fact with z), so there are at most two of them.
  Yet each has degree six, and every neighbor outside H is itself a low
  vertex touching H by the path fact with z. This is impossible.
* Thus H induces a 5-regular graph. Fix i in H and partition the other
  vertices of H into five neighbors B and four nonneighbors A. Each a in
  A has at least two neighbors in B by inclusion-exclusion on the eight
  vertices besides i,a. Each b in B has at most two neighbors in A, and
  at most one if ib is not a link edge (the three uncovered triples on
  ib then all need third points in B). Thus the cut size is both at least
  8 and at most 3·2+2·1=8. All bounds are equalities. In particular A
  is a clique, for every choice of i. Take b in B not linked to i. It
  has just one neighbor in A and so three in B. Let c in B be its
  nonneighbor. Since c has at most two neighbors in A, some vertex of A
  is adjacent to neither b nor c, contradicting the clique property.

For A(45,6,6), apply Johnson to this bound: count all point-block incidences, deleting the fixed point in each row to get an instance at (44,6,5). Thus at most ⌊45·1310/6⌋ = 9825 blocks.
