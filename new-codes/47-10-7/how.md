Brouwer's note that shortening the size-350 construction gives many of
these lengths suggested keeping all drop choices open during the search.
I use the classical inversive plane over F7: the 350 blocks are affine
lines plus infinity, and circles of all nonzero squared radii. Each is
an 8-set; two meet in at most two points (subtract circle equations to
reduce to a line). In the numbering 7*i+j and infinity=49, cut out points
0,1,49. Keep the 123 blocks now of size 7 (Y); for each of the 205 uncut
blocks X, still choose one point to drop. Ignore shorter blocks.

A new 7-set costs a deletion for each Y hit at least three times and
each X hit at least four times. An X hit exactly three times imposes
a restriction instead: its drop must lie in the intersection. I track
possible drops by intersecting bit masks as sets are added. Enumerate
new sets costing at most two deletions. A first search using just pairs
of sets costing one deletion between them stopped at +6, tying 334.
Then, partway down the search tree, exploit all deletions already paid
for: allow cost-two sets in the same kind of trade or as free additions.
The resulting +7 deletes 5 and adds 12.

Run `g++ -std=c++17 -O3 search.cpp && ./a.out`. The last line lists the
12 sets as bit masks (bit i is point i). `./make` uses these masks to
recover the deletions and picks the smallest legal drop in each X.
