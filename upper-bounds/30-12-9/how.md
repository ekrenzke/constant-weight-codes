# A(30,12,9) ≤ 73

Assume a subcode of size 74. I used a **joint shell profile** cut:
let x and y count the words meeting a fixed word Z in 0 and 1 points,
respectively. On the 21 points outside Z, take two copies of each of
the x words, and one copy of each of the y words. Their total incidence
is U = 18x + 8y. Put q = floor(U / 21). The sum of squared point degrees
is at least (2q+1)U − 21q(q+1), by integer rounding. But different words
share at most 3 points, so this sum is at most

    3(2x+y)² + (9−3)·4x + (8−3)·y.

Thus we get a short list of possible (x,y) (`admiss` in the proof).
Any quadratic nonnegative on that list sums to a nonnegative linear
form in the three-word distribution. I separated these inequalities
with an LP, then summed their dual multipliers to give a **single**
quadratic P, checked by enumeration in Lean.

Other terms in the certificate:
* Gram kernels on X,Y from products of membership differences on k
  ordered disjoint pairs in Z and j pairs outside Z. `H` sums the
  first pair out recursively. A Gram matrix on the shell indices
  |X∩Z|, |Y∩Z| multiplies each kernel, preserving nonnegativity of
  the sum. The Hahn lemmas are adapted from limits/29-12-11.
* For each choice of i points inside Z and j outside, sum integer
  scores of the words containing them. Scores depend on intersection
  with Z. For each such sum u use (u−q)(u−q−1) ≥ 0; summing over
  choices of marked points yields binomial coefficients. I looked for
  low-variance scores by integer basis reduction.
* The marginal identity `flux`: the triple sum of v(|Z∩X|)+v(|Z∩Y|)
  equals 148 times the sum of v(|Z∩X|) on X=Y. Also a constant term
  on X=Y minus 74 times that constant on X=Y=Z sums to zero.

With a strict unit added on the full diagonal, the sum must be positive.
But the three cyclic placements sum to a nonpositive number on every
possible triple of intersection sizes and triple intersection, checked
by Lean kernel reduction. The search used Clarabel on a rescaled SDP
and rounding of Gram factors; see experiments/7e1fb83/p9f.py.
