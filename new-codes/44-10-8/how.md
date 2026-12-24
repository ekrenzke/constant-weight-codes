As at length 43 I tried cyclic groups with a multiplier and a tail
permuted by either translation (via reduction mod a divisor) or
multiplication. After a short run came close on 42+2 I tried it
longer with the full unit group as normalizers for root pruning.
38+6 and 40+4 also looked promising but reached only 532 and 508,
using translation to swap all tail pairs. For 42+2, develop six
base blocks by the maps

    x -> a*x+b,     a in {1,25,37},   b in Z/42,

on positions 0..41, also swapping the final pair iff b is odd. The
orbit lengths are 126 four times, 42 and 21, totaling 567. Then add
two more orbits of lengths 6 and 7 from taking residue classes mod 6
and 7 respectively, filling out to weight 8 with tail points. Finally
break symmetry and take part of one other orbit. Its starter is
{4,6,14,18,20,28,32,34}; use translations b = 0..7, 0..3, or 0..1
when the multiplier a is 1, 25 or 37 respectively. Total 594.

To repeat the search:

```
g++ -O3 -std=c++17 search.cpp -o search
./search <input.txt
```

Input starts with length, target, shuffle seed (zero for decreasing
representative order), number of generators and number of normalizer
permutations, threshold 565 for trying additions, followed by the
generators and then normalizers as
zero-based lists. The last output line gives size then starters as
bit masks (bit i = position i), then + signs marking additions.
I enumerate orbits of weight-eight words
using that the four highest positions of a maximum representative
must themselves be a maximum representative among four-subsets.
After internal compatibility checks there are 60,149 candidate orbits.
Search for cliques of compatible orbits (those covering disjoint orbits
on four-subsets), by decreasing orbit size. The first representative
must be maximal also under normalizers. I first stopped after beating 550
(got 553), then letting it run out reached 580. In this final search,
whenever reaching at least 565, enumerate possible individual word
additions avoiding covered four-subsets. Search their compatibility
graph for a clique by greedy coloring and branching; skip graphs
with over 512 vertices. No optimality claimed.
