## A short binary vector orthogonal to all words

This is a refinement of my length-37 parity argument suggested by the
four-word SDP. Suppose there are M ≥ 66 words. For a point x, let
`r = 15−t` be its degree, `λxy` the number of words through x,y, and
`e_xy = 3−λxy` for distinct points (zero on the diagonal). As at length
37, summing intersections of words through x bounds the off-diagonal
sum of squares of λ by `r²+6r`, with equality only if every two words
through x meet in two points. Accordingly

    sum e_xy = 7t,     sum e_xy² ≤ t²+6t.

Cauchy gives t nonnegative. All deficits sum to `540−8M ≤ 12`.
If y has no deficit then `e_xy = 0` by symmetry. So at most `12−t`
off-diagonal entries are nonzero. Summing `e² ≥ 3e−2` over these gives
`t²+6t ≥ 23t−24`, ruling out 2 through 12. Thus t is 0 or 1; equality
holds throughout `7t ≤ sum e_xy² ≤ t²+6t`, forcing e to be 0 or 1 and
**all word intersections even**.

Take a point x of deficit 1 (one exists by divisibility). Mark the
other deficient points y with `e_xy = 0`, at most four since seven have
`e_xy = 1`. The number marked is `540−8M−8`, hence not zero. Their
indicator vector modulo two is the sum of all word vectors plus the
sum of words through x: at y it equals `12−r_y+λxy−12[x=y]` over the
integers (using `λxx = r_x`). So every word contains an even number of
marks. A marked point lies on 14 words but can occur with other marks
at most `3·3 = 9` times. Contradiction.

This proof is self-contained in `solution.lean` importing `CWBounds`.
