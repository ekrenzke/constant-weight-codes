Keep the first 140 additions (positions 513..652) from start, and
replace the quadratic graph part. The new part uses the orthogonal
array given by evaluations at t=0..5 of u+(u+v)t+c t(t+1) and at
infinity (i.e. c), over GF(8) mod X^3+X+1. As usual any three
coordinates determine a polynomial, so any two graphs share at most
two points. No graph has extras, so it meets a fixed addition on at
most two groups in at most two points.

`bmul.py` finds words compatible with all fixed additions on three
groups with or without extras. With all 141 start additions fixed,
I could trade parts of the OA to fit four such words together. By
dropping the last (all four extras), we allow target words containing
three extras. These are much cheaper to add: they only hit 1×1×2
graphs each. Use four such and two with two extras (each hitting
1×2×2 graphs) for 16 changes total. For each conflicting graph,
replace one hit by an extra.

`dynamic.cpp` anneals symbol permutations and the selection of six
mutually compatible target words. Score a graph based on how many
ways there are to drop one hit and choose an extra avoiding conflicts
with any addition (including the targets). Specifically, no retained
pair may be in an addition containing the chosen extra. Once every
graph has options, solve by backtracking: if keeping both shared
points between two changed graphs, use distinct extras on them. Seed
contains target bit masks; for each column, group and permutation; for
each change h=u+8v+64c, column omitted and extra used, all zero based.

This extends my array trades at 58, 59 and the earlier 656 here.
Freezing the point labels of the targets didn't get beyond three.
To repeat the search (order may depend on standard library):

    sed -n '513,652p' ../../start/60-10-7/code.txt >base60
    python3 bmul.py
    g++ -O3 -march=native dynamic.cpp -o dyn
    ./dyn 60 bmul60 6 12 2500 12000 1243 <base60 >newseed
