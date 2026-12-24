# Even weights, intersections at most two

[EvenOverlap.lean](EvenOverlap.lean) proves one bound for arbitrary lengths,
`EvenOverlap.bound`, with three alternatives. Its applications include:

|n|d|w|old → new|r|q|p|T|case|
|--:|--:|--:|:--|--:|--:|--:|--:|:--|
|36|12|8|66 → 65|15|3|4|12|constant|
|37|12|8|74 → 73|16|4|4|0|regular|
|41|12|8|128 → 127|25|5|5|1|single|

These are the direct improvements against `records.tsv`. All three
applications and the infinite family below are proved at the end of the
same file. Compile against `CWBounds.lean` with Mathlib; `#print axioms`
lists only `propext`, `Classical.choice`, `Quot.sound`. The older proofs in
`limits/` stand alone. Column moments, binary orthogonality and intersection
parity are standard tools; I don't know of a publication of these specific
obstructions. The odd-weight case has a different mechanism; see
[OddOverlap.md](OddOverlap.md).

## Statement

For any natural n, even weight w≥2 and natural m put

    j(q,i) = i² + (w−2)i − (2q−1)(w−1)i + q(q−1)(n−1),
    e(q,i) = (w−1)i − q(n−1).

All arithmetic here is signed. Suppose integers r≥0, p and q satisfy
`j(p,r+1)<0` and `j(q,r)=0`. Write `T = nr−w(m+1)`.
Then **A(n,2w−4,w) ≤ m** if one of the following holds:

* Regular: `T=0`, `n(q−1)²` odd, `e(q−1,r)² < n−1`.
* Single: `T=1`, `j(q,r−1) < r−1`.
* Constant: `e(q,r)=0`, `r=q(w−1)−(w−2)`, `0<T<2w−1`, `T≠w`,
  `r−q` even, `q≥0`, `q(T−w−1)<r−1`.

For example, for **every k≥7** take `w=2k+2`, `n=4k²`, `r=k(2k−1)`,
`q=k`, `p=k+1`, `T=w+12`. The constant case gives

    A(4k²,4k,2k+2) ≤ 4k³−6k²+6k−8

(`EvenOverlap.family`), two below `floor(nr/w)`. This compares only with
the elementary column count, not with other bounds in the literature.

## Argument

Take exactly m+1 words. For each point x write i for its degree and λxy
for the number of words containing both x and y. Let Bx count ordered
pairs of words meeting in x alone. Summing intersections of words through
x in two ways gives, for y≠x,

    sum λxy = (w−1)i,    sum λxy² = i²+(w−2)i−Bx.

Putting Exy=q−λxy off the diagonal and zero on it gives
`Bx + sum Exy(Exy−1) = j(q,i)`. Thus no point has degree above r: otherwise
apply this inequality to r+1 words through it, with p instead of q. Losses
`t_x=r−i` sum to T. Every point with zero loss has Bx=0, and every λxy
there is q−1 or q.

* Regular: all losses vanish. Every two words have even dot product so the
  point Gram matrix G squares to zero mod 2. Write it as the sum of
  `(q−1)J`, `(r−q+1)I` and the adjacency matrix H of the λ=q graph. This
  graph has degree e(q−1,r), so all cross terms cancel mod 2. Since
  `n(q−1)²` is odd, every off-diagonal entry of H² is odd. Even the whole
  row sum of H² is smaller than n−1, a contradiction.
* Single: through the one deficient point each word has odd sum of degrees
  on its points, so meets some other word in a singleton. But the total
  ordered count `sum Bx` is at most `j(q,r−1)`, less than r−1.
* Constant: a row with loss t has `sum E=(w−1)t`, `sum E²≤t²+(w−2)t`.
  Rows with zero loss vanish; by symmetry at most T−t off-diagonal
  entries can be nonzero. Summing `E²≥3E−2` on these gives
  `t²−(2w+1)t+2T≥0`, impossible for `2≤t≤T` by `T<2w−1`.
  Thus every loss is zero or one and all rows have `j(q,i)=0`, forcing
  binary E and even word intersections. Pick a deficient x. Mark the
  deficient points other than x which have Exy=0. The mark vector is
  `t−E[x,:]−1_x` with T−w ones. Modulo two it equals the sum of the words
  plus the sum of words through x, since `r−q` is even. Every word must
  therefore meet the marks evenly. But a marked point would need at least
  r−1 co-occurrences with other marks, more than `q(T−w−1)`; and T≠w
  requires at least one mark.
