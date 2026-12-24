## A(29,4,6) ≥ 17724

Partition 29 as 15+14, and take words meeting the 15-set in 1, 3 or
5 points. These three layers can't conflict. Each is a standard matching
of proper Johnson colorings (the product idea for distance four; the table
marks this entry with p). A proper coloring of the k-subsets assigns
different colors whenever two share k−1 points. Thus each paired color
class gives Cartesian products of distance ≥4 and different class products
can't conflict either.

* 1: take all 2002 five-subsets on 14 points, paired with their sum mod 15.
* 3: partition triples on 15 points into 13 Steiner triple systems; delete
  one point for the partition on 14. Size 13·35·28=12740. I found a large
  set by exact cover on the pairs and the triple orbits of translation of
  13 points (fix two), requiring one triple per orbit and symmetry under
  multiplication by 3. To repeat: `g++ -std=c++20 -O3 sts15.cpp && ./a.out`.
  Output bit masks are the base system used in `make`.
* 5: use 14 colors to cover **2982** of 3003 five-sets, as follows.

### Trading in the 7+8 product

`make` contains the construction including my two small searches. Split
15 into A and B, labeled 0..6 and 0..7; 7 denotes infinity. Start with
colors 0..6 (E) when the B count is even, 7..13 (O) for odd. Combine
proper colorings modulo 7 for each split. In the middle two layers this
is a sum of labels. On B pairs use round-robin coloring c2. On B triples
use c3, sum mod 7, with infinity replaced by a member of the remaining
pair selected by the quadratic residue tournament mod 7. This works
because doubling preserves the residues. For B count one, starting with
just the finite B labels omits 35 words.

To gain words, I looked for two-color switches between layers that don't
propagate through the entire coloring. Take S={2,3,4,5,6}; call c=6 its
sum mod 7. In layers with at least two B points, on words using exactly
those five labels (each from either A or B), swap c and c+7. Do this also
for all translates by i mod 7, with color index c−2i (infinity is fixed).
The middle two layers cooperate because finite swaps preserving sums
must preserve labels; c3's substitution for infinity would have to be a
label not in the B pair in order to cause a conflict. At the B-rich end
I imposed analogous conditions: one A point a and four B points must
get color c on this support before the swap. `rec` solves for proper
colors of four-sets on B for a=0, with extra inequalities so that
translating to the other six a's doesn't duplicate a color. Five B
points use c3 on complements with a linear adjustment to align colors.

For five A points use the cyclic 1-factorization with base missing
pairs (6,3),(5,4),(2,0). Only one word of color c here contains a
four-subset of S, namely S−{2} as its four-subset. Thus for four A and
one B points I can also use color c on our support except at S−{2}.
This supplies 4 E words per translate. Now place color c+7 on 33 of
35 A rows, instead of all 35; `solve` chooses the B positions, enforcing
proper coloring and disjointness from other translates. `av0` rules out
occupying an E position or touching a switched 3A+2B word of the same
color. In all we gain (4−2)·7=14 words, verified by `check_code.exs`.

Earlier I did one switch by hand for a gain of one. Trying two orbits of
switches didn't work with these constraints. Other ideas that didn't work:
sum mod 14 plus giving four-sets with infinity a repeated element, searching
the choices by local changes under various symmetries; and mod 13 plus
two special points and one free color.
