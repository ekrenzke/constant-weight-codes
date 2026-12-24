# A(37,10,8) ≤ 831

Compile `solution.lean` with CWBounds available. This is a support argument for the deficits in the Johnson bound, developed in parallel with 52d9468's work on the one-deficit case.

For an i-set A the number of words through A is bounded by R_i. From i=0 up the bounds are [832, 180, 35, 6, 1]: the final bound 1 comes from minimum distance, then R_i = floor((n-i) R_(i+1) / (w-i)) by double counting. Call the shortfall from R_i the deficit. The sum of deficits of the (i+1)-sets containing A equals **(w-i) times A's deficit plus the remainder** in this division.

Suppose there are 832 words. Then the point deficits sum to 4, hence are supported on a set D of at most 4 points. The remainders at i=1 and 2 vanish. Thus every pair and triple not contained in D has zero deficit.

Any triple clearly has deficit at most 6.

Now for a pair in D at most 2 triples through it can have positive deficit, so its own deficit is at most floor(2·6/6) = 2. For a point in D likewise at most 3 pairs through it contribute, giving deficit at most floor(3·2/7) = 0. This contradicts the required positive point deficit sum.
