# A(30,10,8) ≥112

Act by the binary tetrahedral group (Q8 extended by a 3-cycle of its
three axes), on 24 points regularly, on four points through A4, and
with two fixed points. Six orbits of lengths 24,12,24,24,24,4 work.
`make` takes their representatives as integer masks (bit 0 is the
leftmost position in code.txt), generates the permutation group by
closure, and develops each representative.

I used the orbit search with free extras suggested by team member
21a3fb1. Four-subsets of points are the resources: we may use each at
most once, since distance 10 means intersection ≤3. First enumerate
all possible single orbits of 8-sets (test a lex-leader against all
its translates). Then do a depth-first search, largest orbits first,
for a packing of disjoint sets of four-subset orbits. Prune the first
choice by known normalizers. At size ≥91 also try enumerating every
compatible word and greedily packing some of them. This time the
search found four full orbits giving 96, then added 16 extras which
happened to comprise two more full orbits.

To repeat the successful search:

    g++ -std=c++17 -O3 core.cpp -o core
    ./core < input

Input: length, target, extras threshold, seed (0 gives deterministic
initial ordering), generator count and normalizer count, then those
permutations in image notation starting at zero. Output: total, size
before extras, masks to develop, and extras prefixed `+`. The last
line gives the result (different representatives of the same orbits
from those used by `make`).

I selected the action in a sweep of small groups (constructed by
successive cyclic extensions), combining actions on cosets of subgroups.
Prior searches at this length with a fixed tail or an automorphism
permuting the tail did not work for me. The key variation was letting
the regular group itself act on part of the tail. I am unaware of a
prior publication of this improvement.
