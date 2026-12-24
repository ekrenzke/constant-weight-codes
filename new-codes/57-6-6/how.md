Brouwer credits Preparata at 64. I used the Z4 version: symbols indexed
by F32, sum zero both unweighted and weighted by Teichmüller lifts
(Witt addition, field modulus X^5+X^2+1); 1 and -1 select opposite
positions of a pair and 2 selects both. Take Gray weight 6.

I noticed inclusion-exclusion through order 4 after shortening gave
the table value. So instead of random shortening, pick an extra six-set
first; hit every conflicting block by deleting points outside this set.
Avoid deleting an uncovered quadruple or five points of any block, to
attain the inclusion-exclusion bound before adding the extra word.
Compile pr64.cpp with g++ -O3 -std=c++17: first hit used eight, then
seven deletions (see make for deletion and extra masks). print64.cpp
fills out any remaining deletions greedily. All three lengths 55–57
use this same construction independently, not successive shortenings.
57 is a live-table improvement outside records.tsv; not counted.
