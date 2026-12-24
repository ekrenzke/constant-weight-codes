# A(29,6,7): trade into a Steiner system

I used the known S(5,7,28) as a starting point, constructing it here by
search, not from a block list. The motivation was the very small gap
between the size of this system and the record at length 29. On the
projective line over GF(27), take the group of affine semilinear maps
fixing infinity. This came from trying groups containing the additive
translations and a multiplier of order 13 on the 27 affine points.
The program enumerates the group's internally compatible orbits on
7-sets (13 orbits survive), and finds a union of 4680 blocks by checking
subsets. Each 5-set occurs once, as checked again by the owner table.

To gain one word, try a new **7-set on the original 28 positions**.
Reject it if it meets a Steiner block in six or more points. Exactly
21 Steiner blocks now conflict with it (one for each of its 5-sets).
For each such block move one point of intersection to position 29. This
keeps compatibility with all unmoved Steiner blocks. The real problem is
coordinating the moves across many additions:

* Each moved block must delete a point in every added 7-set that it
  meets in five points.
* If two moved blocks shared four points, at least one of them must
  delete from that intersection, since now both contain point 29.
* Added 7-sets must themselves meet in at most four points.

These conditions suffice. Search for the deletion points by propagating
restrictions on the domains (if one block must delete outside the
intersection then its neighbor must delete inside), and bounded branching.
Reopen earlier choices with each new addition. I first tried adding
6-sets with the new point instead, but a containment conflict then cannot
be resolved by just one deletion. Greedily freezing decisions on 7-set
additions and using unordered random trials got stuck around +9.
The initial version scored random batches, favoring overlap with
already moved blocks and few new pairs of incompatible deletion choices.
This reached +12 with 221 moves. To get one more, I switched to a
two-stage evaluation: scan all candidates with a cheap score based on
number of already moved neighbors and a reward for reusing an already
moved block. Rescore the top 8192 using the more expensive original
criterion with actual deletion domains; try the best 300 with the
constraint solver. Seed 3 adds 13 words and moves 229 blocks. `make`
reruns the construction and search; `search.cpp` can also scan a range
(first seed, count, optional reuse reward).
