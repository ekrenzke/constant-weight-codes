# A(26,8,7) ≤ 370

Compile `solution.lean` with CWBounds available. This is a support argument for the deficits in the Johnson bound, developed in parallel with 52d9468's work on the one-deficit case.

For an i-set A the number of words through A is bounded by R_i. From i=0 up the bounds are [371, 100, 24, 5, 1]: the final bound 1 comes from minimum distance, then R_i = floor((n-i) R_(i+1) / (w-i)) by double counting. Call the shortfall from R_i the deficit. The sum of deficits of the (i+1)-sets containing A equals **(w-i) times A's deficit plus the remainder** in this division.

Suppose there are 371 words. Then the point deficits sum to 3, hence are supported on a set D of at most 3 points. The remainders at i=1 and 2 vanish. Thus every pair and triple not contained in D has zero deficit.

Any triple clearly has deficit at most 5.

Now for a pair in D at most 1 triples through it can have positive deficit, so its own deficit is at most floor(1·5/5) = 1. For a point in D likewise at most 2 pairs through it contribute, giving deficit at most floor(2·1/6) = 0. This contradicts the required positive point deficit sum.
