# A(37,8,8) ≤ 7491

Point, pair, triple caps are 1620, 315, 54; the first two divisions from triples up to points have zero remainder.
The triple cap follows by direct Johnson counting down from the cap of one on five-sets.

At the ordinary Johnson ceiling the sum of point deficits is four. Zero remainders imply that the pair deficits around a point sum to seven times its deficit, and the triple deficits around a pair sum to six times its deficit. In particular all deficits are supported on some four points. The total deficit on pairs is 14. But in each of the three complementary pairings, the two pair deficits sum to one sixth the *same* quantity (sum of all four triple deficits), contradicting 14 not divisible by three.

The Lean proof adapts the nested deficit counts from 26-6-7 and proves the four-point obstruction explicitly.
