### One-point switch to 83 blocks on 52 points

Start with my 82 blocks at n=51 (see `../51-10-6`). To gain one block
on adding a point, rather than directly filling a hole of size five
(none available), free the pairs for a new block A by changing old blocks.
Require every old block to contain at most two of A. If it contains two,
replace one of them by the new point. Choose which one so the resulting
five-point remainders are all disjoint. This frees every pair of A,
and no pair containing the new point is used twice. In this example the
pairs to free form a star plus one edge, so six replacements suffice.

`g++ -O3 -std=c++17 sw.cpp -o sw && ./sw ../51-10-6/code.txt`
searches for the first successful A (as a bitmask) and lists the old
blocks to change, then counts successes. It grows A in increasing order,
checking choices of orientation of newly encountered conflicts,
rejecting if more than six (since for each one we must retain a distinct
point of A). To get the exact list of changes, run
`python3 switch.py ../51-10-6/code.txt` (first result). Entries following
A are (index of old block, removed point), numbering from zero.
`make` develops the same initial packing as for n=51 and applies these
changes. Earlier symmetric searches (see tried.md) failed to reach 83.
