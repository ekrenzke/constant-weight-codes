Keep the 94 additions of start, rebuild the quadratic orthogonal array,
then trade within the array. Goal: support a new word on three groups.
No compatible 3+3+1 existed; `cand.py` finds 24 compatible 2+2+3's.

Regard the three groups as evaluations at 0, 1 and infinity (leading
coefficient). For values u,v,c there, use the quadratic
u + (u+v)t + c t(t+1) over GF(8), modulus X^3+X+1. Take another four
evaluation points among 2..7. As any three coordinates specify the
polynomial, exactly twelve graphs conflict with a proposed word. Each
of these graphs must give up one of the three hits and pick up the
extra point. Unlike the 58 and 60 trades it's impossible to change
the same column on every graph: two graphs keeping the same other
two hits would also now share the extra point.

`cc.py` and `omit.py` enumerate templates of 12 graphs on 2x2x3 grids
with labels {0,1},{0,b},{0,h,k}, recursively picking the omitted
coordinate of each graph so no two changed graphs still share two
old points. `p57.cpp` then assigns the template's first three columns
to the candidate, permutes the remaining columns and backtracks on
symbol labels, assigning the most constrained symbol first. The new
condition here is that a pair of points in a changed graph must not
both be in a fixed addition containing the extra. This suffices:
unchanged graphs have no extra, and meet fixed additions in at most
two points (one per group). Seed: new word as bit mask and four
evaluation points; group with point labels (-1 means fill unused in
order) per column; u,v,c and omission index per change.

To repeat the search from this directory:

    tail -n +513 ../../start/57-10-7/code.txt >init57
    python3 cand.py
    python3 omit.py
    g++ -O3 p57.cpp -o p57
    ./p57 >seed

This extends my array trades at 58 and 60; the two-group-only route
(try for 95 additions at 28 triples-with-extra pairs) did not work,
as recorded in tried.md.
