# A(31,4,5) ≤ 6229

Interpret the code as a 4-packing by 5-sets; let L be the uncovered
4-sets. Every triple has even degree in L. At a fixed pair the link
graph thus has even vertex degrees; its size mod 3 is 1 by counting
covered sets (each block on the pair covers three). Since a single edge
is impossible, each pair has leave degree at least 4. Thus the code
pair degrees are at most 134 and point degrees at most 1005.

Suppose we attain the resulting Johnson bound 6231 or fall short
by just one. The sum of point deficits from the cap is then 0 or 5.
Since the cap is exactly (n−1)/4 times the pair cap, outside some
5-set K of black points, all points are good, i.e., all incident
pairs have leave degree 4. Call points outside K white. Write l = |L|.
The two cases respectively give l = 310 or 315, and the total t of
leave degrees on the ten pairs within K is 40 or 70.

* At a white point x every pair link with x is a 4-cycle (simple,
even, four edges). Thus each leave quad through x lies in a **fan**:
three disjoint pairs B,C,D with every transversal making a quad
with x. Indeed the other three vertices each have one alternative,
and alternatives can be substituted independently: in the link of
x and any fixed vertex of the three, swapping either of the other
two for its opposite preserves adjacency to both choices of the other.
* If two of B,C,D contain white points, say y in B, z in C,
take w in D. Form A from x and its alternative at y,z,w. The fan at y
through x,z,w has pairs A,C,D, and similarly that at z has A,B,D.
This follows since a triple containing a white point and contained in
a leave quad has exactly two completions. Thus the three fans agree
on the pairs, and the four pairs are mutually disjoint.
* Every white point of the eight has the corresponding fan. For example
for a white a in A, use the fan at y on A,C,D; the fan at a through
y,z,w must have pairs C,D and the completions of a,z,w, i.e. B by
the fan at z. Similarly for a white point of D, use the fans at x and y.
Therefore the **frame** A,B,C,D contributes all its transversals
except possibly all-black ones. It is unique up to permuting pairs
on any nonblack transversal: use a white point in that transversal
to determine the other three pairs via triple completions, then a
white point among those pairs to determine the first pair.
* Otherwise exactly two pairs C,D are entirely black. Their cross
pairs form a cycle Z on K minus some p. Split this sparse fan into
**pieces**, one for each y in B: a piece consists of the four quads
formed from x,y and an edge of Z. Through a white x there is only
one such sparse fan up to order, since any two cycles would share
a point and fans through x sharing another point agree (their common
pair link determines two of the three pairs; any other link in those
two pairs determines the third). At a white y in B, the same cycle
is forced by triple completions, with x in the remaining pair.
Consequently pieces are disjoint unless identical, and disjoint from
frames. Each cycle used has at least three pieces: two at x and
another at some white y in B.

Let f count frames and s count pieces. For p in K let a_p count
frames with transversal K minus p, v_p indicate whether that quad is
in L, and m_p count pieces whose cycle omits p. Put d = sum a_p,
r = sum v_p, so l + d = 16f + 4s + r. Also

    12d + 4s + 6r ≤ t.

Indeed a full frame has at most two black transversals; if one,
six black pairs have frame degree four, and if two, at least nine do.
Subtract six per black transversal, add six per actual black quad.
A piece contributes at least four. Count quads avoiding p modulo 4:
full frames contribute multiples of 4 and the point degree in L
is a multiple of 4 by subtracting covered quads. Thus

    l + 2s ≡ 2m_p + v_p − a_p (mod 4).

The lemma `scalar` checks the short arithmetic elimination. For l
even we have r ≤ d, for l odd r + d ≥ 5. If the left side of the
congruence is 1 mod 4 then m_p + 3a_p + 6v_p ≥ 6 since nonzero m_p
is at least three; for 3 mod 4 interchange a_p,v_p. Sum over p.
Two possibilities remain across the two lengths 25 and 31:

* l=315, d=5, r=s=0. All a_p are one, so each black pair degree
is −3 mod 4, hence at least 13 using the original mod 3 condition.
This exceeds the budget.
* l=200+5z, d=0, r=5z (z=0 or 1), s=2 mod 4. All m_p are even.
Each black pair degree is 3z plus a multiple of four from frames
plus a piece contribution not equal to one: a contribution of one
from a piece requires a cycle edge, hence at least three such pieces.
So degrees are at least 4+3z, hence exactly that by t. Two distinct
cycles omitting the same p would share an edge and contribute at least
six there, impossible. Thus m_p ≤ 4, so m_p is zero or four;
these cannot sum to s.

The Lean proof contains both the structural and arithmetic arguments.
