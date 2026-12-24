Use the Suzuki–Tits ovoid as in 57-12-8, but **delete five points and
add one fresh point**. Puncturing either this or the classical Möbius
plane at four points had given me at most 474, even with additions as
in 60-12-8. Here the five deletions are infinity and mask 2569, i.e.
0,3,9,11 in the same indexing as 57-12-8. There are 210 circles with
8 points left and 240 with all 9 points; keep the former and delay
one omission per circle for the latter. Find 25 new blocks on seven
old points and one common fresh point, for 475 total.

`./make` reproduces this from the deletion mask. First DFS builds
potential additions (seven or eight old points), forbidding the third
point on any 8 and fourth on any 9. Next, a maximum clique search with
greedy coloring bounds selects additions, requiring pair intersections
at most two (including the fresh point if used by both) and nonempty
sets of possible omissions on each 9: whenever an addition hits three
of the nine, intersect the set with the three hits. Finally omit the
first feasible point per 9. The distance follows from the circle
intersection property checked explicitly in `suz.h`, plus the conditions
just described.

`g++ -O3 -std=c++17 suzc1.cpp && ./a.out 6 3` runs the search that
found this. The arguments are max deletions and allowable deficit
against no four deletions concyclic. Patterns are reduced as in 57-12-8.
This search also tests losing one extra circle, with at least two new
blocks in conflict with it (not used in the solution, c=520).
