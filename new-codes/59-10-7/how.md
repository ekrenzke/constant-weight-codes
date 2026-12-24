Construct 512 quadratic graphs over GF(8) and add words on pairs
of eight-point groups plus at most one of three extras, as in the
neighboring start entries. Build a cyclic family of 126 additions
from scratch. This alone would tie the table. Two new words each hit
four groups. To allow them, alter 14 of the quadratic graphs.

`full59.cpp` builds partitions of a group: pick three disjoint systems
of 8 triples with no repeated pair within a system, one system per
extra point. Then pick six quads consuming four unused triples apiece.
Keep the remaining triples. The 38 pieces may be used once each.
Pair quads with plain triples, and distinguished triples with triples
distinguished by the same extra. Generate compatible six-word sets
on directed pairs of groups using twelve different pieces (also
between opposite ends), then three sets with disjoint piece lists.
Take directed pairs (i,i+d mod 7), d=1,2,3, one set per difference.
This ensures compatibility within any two groups; words on just one
shared group work by the local partition rules. `orbits` stores
mask,mask,extra bits,d for each base word. An attempt to add a word
on two groups plus all extras failed; ignore legacy bonus bookkeeping
and an unverified 19th output line from that approach.

`mg.cpp` generates further words compatible with all these additions.
None on three groups worked in my search. Previously, I fitted
one word of type 1+1+2+3 by annealing. Now consider two words of type
1+1+1+2 plus two extras each. Arrange graphs as in `make`: evaluation
at t=0..5 and leading coefficient of u+(u+v)t+ct(t+1) mod X^3+X+1,
with column and symbol relabelling. For each of these new words, there
are seven triples on three distinct groups. Choose labels so all 14
triples lie on different graphs (three evaluations determine a graph).
On each such graph, replace one hit by the extra point *not* in the
corresponding word.

`cs59.cpp` samples pairs of new words, permutations of columns, and
labels for points of the new words. First list possible choices for
which hit to drop: the two retained hits must not occur together on
any other word with this extra. A pair of changed graphs with the
same extra must not keep two common points. For every remaining
symbol in the changed graphs, assign its label in its own group.
These assignments are subject to binary constraints (distinct labels
in each group, and no pair in any fixed addition with the chosen
extra). Use backtracking with propagation, trying the smallest domain
first. The seed gives the new words as bitmasks, then the group and
labels for each polynomial coordinate, then h=u+8v+64c, coordinate
omitted and extra added, all zero based. `make` simply applies the seed.

Repeat search in this directory with g++/libstdc++ (search order may vary):

    for f in full59 mg cs59; do g++ -O3 -march=native $f.cpp -o $f; done
    ./full59 | head -18 >orbits
    ./make | sed -n '513,638p' >init59  # only uses the orbit part
    ./mg 59 4 <init59 | awk '$1=="1112C"{print $2}' >dm59c
    ./cs59 100 dm59c 40000000 <init59 >newseed
