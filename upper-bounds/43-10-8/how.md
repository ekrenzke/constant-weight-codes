# A(43,10,8) ≤ 1708

A 4-set is in at most one word; a triple is therefore in at most
⌊40/5⌋ = 8. A pair is in at most 53: if 54, then the triples
extending the pair have total deficit 41·8 − 6·54 = 4. An extension
of positive deficit would leave at least five uncovered quadruples,
so at least five other extensions would have positive deficit too.
This proves the needed 41-10-6 bound internally.

Thus the point cap is 42·53/7 = 318, with equality forcing every
incident pair full. At size 1709, total point deficit is 2. Each
deficient point would need at least seven units of pair deficit
from at most one other deficient point. But given points x,y, the
number of words containing x and avoiding y is bounded by
A(41,10,7) ≤ ⌊41/7 · ⌊40/6 · ⌊39/5⌋⌋⌋ = 269. Hence the pair
occurs at least 316−269 = 47 times, deficit at most six.

## Reusable test

For length n, weight w, distance d, suppose the pair cap z gives
an exact integer point cap v = (n−1)z/(w−1). At candidate size M let
k = nv−wM be positive, and let a be an upper bound on A(n−2,d,w−1).
Put b = z + a − v, assumed nonnegative. If y has point deficit Dᵧ,
any pair xy has deficit at most b + Dᵧ by shortening through y and
avoiding x. For a deficient x, only other deficient points can
contribute to its incident pair deficit. Therefore

    w−1 ≤ (w−1)Dₓ ≤ (k−1)b + (k−Dₓ) ≤ (k−1)(b+1).

Violating this test excludes M. This includes the unit-deficit
obstruction and works here with k=2, b=4. The formal proof uses
the slightly looser uniform bound b+k on losses per contributing pair.

`Solution.lean` imports CWBounds only; check with `lean -j1 Solution.lean`.
