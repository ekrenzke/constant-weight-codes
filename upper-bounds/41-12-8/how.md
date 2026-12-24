## A parity bound from one deficient point

After the four-word SDP experiments suggested studying tight column
moments at length 37, I looked for almost regular cases. At length 41
the ordinary Johnson argument allows 128. Suppose this is attained or
exceeded. Fix a point x with degree r and write `a_y` for the number of
words containing both x and y. As at length 37 the off-diagonal
entries sum to `7r`, with sum of squares at most `r²+6r`.
**The slack** is exactly the number of ordered pairs of words meeting
only at x. Cauchy gives `r ≤ 26`; applying `a² ≥ 9a−20` gives the slack
at most `r²−57r+800`. This rules out 26, and gives a budget of zero at
25 and eight at 24.

The degree sum is at least `128·8 = 41·25−1`, so exactly one point
has degree 24 and all others 25. Each word through that point has
odd degree sum on its eight points. Thus the sum of its intersection
sizes with all words is odd: there must be a word meeting it once.
These 24 ordered pairs exceed the total budget of eight. This argument
does not use any other table entry. `solution.lean` imports `CWBounds`.
