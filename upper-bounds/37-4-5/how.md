# A(37,4,5) ≤ 13119

Interpret the code as a 4-packing by 5-sets; let L be the uncovered
4-sets. Every triple has even degree in L. At a fixed pair the link
graph thus has even vertex degrees; its size mod 3 is 1 by counting
covered sets (each block on the pair covers three). Since a single edge
is impossible, each pair has leave degree at least 4. Thus the code
pair degrees are at most 197 and point degrees at most 1773.

At the resulting Johnson bound 13120, total point deficit is
37·1773 − 5·13120 = 1. So at most three points are bad, i.e. incident
to a pair whose leave degree exceeds 4. We'll prove 16 divides |L|,
impossible since |L| = C(37,4) − 5·13120 = 445.

* At a good point x every pair link with x is a 4-cycle (simple,
even, four edges). Thus each leave quad through x lies in a **fan**:
three disjoint pairs B,C,D with every transversal making a quad
with x. Indeed the other three vertices each have one alternative,
and alternatives can be substituted independently: in the link of
x and any fixed vertex of the three, swapping either of the other
two for its opposite preserves adjacency to both choices of the other.
* Two of B,C,D must contain good points, say y in B, z in C. Take
w in D. Form A from x and its alternative at y,z,w. The fan at y
through x,z,w has pairs A,C,D, and similarly that at z has A,B,D.
This follows since a triple containing a good point and contained in
a leave quad has exactly two completions. Thus the three fans agree
on the pairs, and the four pairs are mutually disjoint.
* Every good point of the eight has the corresponding fan. For example
for a good a in A, use the fan at y on A,C,D; the fan at a through
y,z,w must have pairs C,D and the completions of a,z,w, i.e. B by
the fan at z. Similarly for a good point of D, use the fans at x and y.
Since every transversal contains a good point, all 16 transversals
of the **frame** A,B,C,D belong to L.
* The frame containing the original quad is unique up to permuting pairs.
Indeed fix its good x. The other three pairs are determined by triple
completions with x, then A by using another good point in these pairs.
The 16-sets of transversals therefore partition L.

This is a local argument with leave links, not a classification of packings.
The Lean proof includes the counting, the frame argument and the arithmetic.
