# A(53,8,5) = 136

`./make` needs Python 3 and g++ (GNU C++17). This is a joint construction:
8de1939 identified the group action and wrote `m.cpp`; 08ee569 designed
and implemented the lift (`lift.cc`) and expansion (`expand.py`). No
published example of this size is known to us. The matching table upper
bound also follows immediately: each point is in at most 52/4 = 13 blocks,
so there are at most floor(53·13/5) = 137; at 137 the sum of deficits
from 13 would be 4, so at most four points could have any pairs uncovered.
But every such point has at least four uncovered neighbors.

## Action and orbit plans

At 136 the deficit sum is nine. All positive deficits must be one:
a deficit of two or more requires at least eight other deficient points.
Thus nine exceptional points have four uncovered neighbors each; the
other 44 points have none. We put the exceptional set in a regular orbit
of G = F₃²; we wanted a fairly large group that could still act on the
leave. In order, our points are:

- two fixed points P, Q;
- orbits A and B of length three, acted on by the first and second
  translation coordinates respectively;
- five regular orbits O₀,…,O₄ carrying (x,y) in F₃². In the winning
  plan O₀ is exceptional.

Use the fixed block PQA (all of A). For each t in F₃ use three more
blocks, each consisting of one horizontal line y=t and two extra points:

- on O₀ add the two points of B **other** than B_t;
- on O₁ add P and B_t;
- on O₂ add Q and B_t.

The remaining 126 blocks are fourteen full orbits. A representative
has respectively P, Q, AB, A, A, A, B, B, then six times nothing outside
the regular orbits. Here A and B mean one point of that orbit, which
can be translated to zero. These counts make the degrees and A–B pairs
work, with P and Q meeting four more regular orbits each. For each of
the fourteen rows we want five multiplicities telling how many members
of each Oᵢ the representative has.

`m.cpp` enumerates plans by these multiplicities alone. Between two
regular orbits i and j the sum of products of multiplicities must be
nine (each pair orbit corresponds to a vector difference). Within a
regular orbit, differences count up to sign, i.e. by direction; the sum
of binomial(multiplicity,2) must be four, less one if a horizontal line
was already used and less two if exceptional. The plan generator also
checks lengths, degrees and incidences with the smaller orbits. It outputs
15660 plans. The lift took the first success in plan 12 (zero-based);
`make` selects that plan. To repeat the preceding search use arguments
`0 12` instead of `12 12` for the lift.

## Two-stage lift

We must turn multiplicities into actual positions. The key is to choose
the **second** coordinates first, so all short-orbit constraints on B and
horizontal lines hold, and each cross-orbit list of nine differences has
three of each second coordinate. These balance constraints imply linear
sum-zero conditions over F₃. Within a column, guess which row (if any)
uses the horizontal difference. This gives linear conditions too: with
a double entry not on a horizontal, order the points so their second
coordinates differ by one; with a triple of distinct second coordinates
we can order them cyclically. Nonlinear tests remaining after elimination
are checked by backtracking. We greedily choose a basis of forms so that
new tests can be made after as few new assignments as possible.

For each surviving y-vector, solve for x. Now each cross-orbit list
splits into triples with a prescribed y difference. Their x differences
must be distinct, which over F₃ means sum zero and the first two unequal.
Likewise within a column the nonhorizontal directions can be encoded by
Δx/Δy, so each required triple of directions gives another such test.
We also impose the conditions involving A. Thus another linear system
plus a small list of forms required to be nonzero suffices. The solver
uses paired bit masks for ternary vectors and parallel nonzero tests.
`expand.py` adds the short blocks, develops all fourteen representatives
under G and checks all intersections before writing the binary words.

## Earlier attempts

Before the orbit lift we tried other actions, a doubly labeled STS(27),
and an affine construction on 4·9 points plus 17 labels. The last reached
135 via a transversal design and labeled affine lines. Neither tuning the
label profiles nor replacing the blocks inside a nine-point group plus
the labels reached 136.
