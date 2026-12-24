First 756 from the GF27 group search at (29,10,13) with an appended
zero; the full group only got 756 at length 30 too. As at 32-10-15,
I tried dropping the multiplier symmetry for additions. Greedy on
translation orbits tied 945 but my tie let in no further words. I took
DFS ties in order and got another three using minimum conflict greedy.

Run python3 f27.py, compile groupd, fixd, all27, fill27 with g++ -O3.
cut -d' ' -f1-29 grp27.13 | ./groupd 29 13 10 243 > starters
(cut -d' ' -f1-30 grp27.13; grep '^756 ' starters|head -1) | ./fixd 30 13 10 0 > free
./all27 189 free 1 27 > ties
Pipe each tie separately to ./fill27 free 1 until it gives output.
