First reach 10156 at (49,6,6), via trading in a code at 48. Compiling the search:
`g++ -O3 -std=c++17 bit47.cpp -o bit47; ./bit47 <a0.in` (libstdc++).
Enumerate orbits on 4-sets and internally valid orbits on 6-sets under
translation and multiplication by 25 mod 47. Two 6-orbits are compatible
if they use disjoint lists of 4-orbits. Enumerate size-8 cliques; this
matches 8648. I tried extending all eight solutions; the second, whose
representatives are the decimal masks in bite.in (after the generators
extended by two fixed points), admits 1081 addable words containing a
new point. All of them fit together, giving 9729 at 48, a tie. A second
new point that way gave just 136 further words by local search. Using
other 8648 cores with more addable words but more conflicts, or using
shears and scalar squares on F7², also fell short.

But many of the *non*-addable words have only one conflict. Group by
that conflict, and use each 1-for-2 or 1-for-3 trade as a candidate
worth 1 or 2. More precisely, `bite.cpp` tries trading out any one of
the 8648 words and adding two or three mutually compatible words with
5 of the 47 old points, plus the second new point. There are 14053
pairs and 3243 triples. Also use as candidates the 1081 possible free
additions containing both new points. This is now weighted independent
set: vertices conflict if they remove the same word or put in words
intersecting in ≥4 places. `solve.cpp` tracks the cost of forcing any
vertex into the set (weight of neighbors currently selected minus
weight of vertex). Repeatedly make improving moves; on plateaus prefer
cost-zero moves and break ties by age on a random sample, with some
random kicks. The best I got in 3M steps was 108 free additions, 71
pair trades and 124 triple trades: 9729+427. `make-base` runs this through
that step. An additional greedy pass didn't improve that solution.

Further refinement: add 4 to 10156 by small trades. `make-base` produces
the earlier solution. I used `g++ -O3 -std=c++17 et.cpp -o et` and
`./et K 500000 FILE` on its output, repeating on each new solution,
trying K = 4, 5, 6 until the first gain. K caps the total number of
old words removed. `polish.txt` records the successful trades in order
(m, m additions, m−1 removals; leftmost bit has weight 1). The number
of nodes explored is capped too.

The candidate pool (`cap.cpp`) comprises words hitting 1–4 old words,
where a hit means sharing at least four points. Search by DFS for a
minimal collection S of mutually compatible candidates hitting fewer
than |S| distinct old words. Every old word hit by S must be hit at
least twice: otherwise removing its sole attacker gives a smaller win.
So if any old word has just one hit so far, branch over the remaining
compatible candidates hitting it. Otherwise branch over candidates
hitting any old word already hit (a minimal win has connected incidence
graph). Pairwise compatibility among the incoming words is tested as
each is chosen. This was more effective here than random swaps.
