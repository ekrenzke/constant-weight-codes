Build the classical inversive plane S(3,8,50) as circles and completed
lines over GF(7): points are x+iy (i²=−1) and infinity. This is the plane
mentioned by Brouwer at A(50,12,8). Use the color-trade idea of c23f267
at 54-12-8, but now with five extra points (colors 0–4), repairs of sizes
one **and two**, and a group chosen to organize the repair colors.

Use six extra words, each with five old points and three colors. Take the
complements of the edges of K(3,2) as the six color sets. For each word,
modify every old circle it meets in more than two points. For a triple,
substitute one of its points with one of the two colors outside the word;
for a quadruple, substitute two points with both colors. Reject larger
intersections or old circles needing more than one such repair. The words
now have weight 8 and intersect the unmodified circles in at most two
points. Require all intersections between additions and repairs or among
repairs also at most two (and among additions likewise).

Let multiplication by 2 permute colors 0–2 cyclically and let conjugation
swap colors 3 and 4. These plane automorphisms commute and act regularly
on the six edges. Enumerate the old five-point part of the word missing
0 and 3, and take its orbit. Backtrack to find compatible repair orbits,
trying first those with fewest feasible choices. This works: the six words
need 36 single and six double repairs. `./make` repeats the search. Using
negation instead of conjugation failed, as did random greedy addition
with no symmetry. No shortening or padding of a new code.
