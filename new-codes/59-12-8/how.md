Start with the Möbius plane S(3,9,65), as suggested on Brouwer's
A(n,12,8) page. The 64 finite points are `x+u*y` indexed by `x+8*y`,
x,y in GF(8) mod z^3+z+1 and u^2+u+1=0. Circles are affine lines with
infinity added, or translates of the sets x^2+xy+y^2=c for c nonzero.

Delete infinity and the five finite points in bitmask 17833987 (0,1,13,20,24).
Keep the circles with 8 points left. Keep **all but one** point of each
circle of size 9, but delay choosing that point. This gives 425 blocks so
far. Seek extra blocks using at most two points of each 8 and three points
of each 9. DFS enumerates all possibilities by point, then selects a subset
of these additions with pairwise intersections at most two and compatible
omission sets on the 9s: a triple in an addition constrains the omitted
point to lie in that triple. Here there are two possible additions and
both fit together. Choose the lowest permissible omission on each 9.

`g++ -O3 -std=c++17 mob.cpp && ./a.out` scans deletion patterns up to
projective semilinear equivalence, pruning those losing more than three
blocks vs the ideal of no four deletions concyclic. The rows are n, mask,
base size, '+', available additions, maximum simultaneous additions,
search nodes. Several other 425-block patterns gave no improvement.
`./make` uses the selected mask and reruns both DFS steps.
This uses the same method as 60-12-8, but is not a shortening.
