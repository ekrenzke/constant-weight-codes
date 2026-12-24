I extended the same 396-word length-36 code that I found for
37-14-14. Its four orbits have sizes 252,72,36,36; PSL(2,8) on
unordered pairs of the projective line acts on the 36 coordinates.
I found those orbits by searching for compatible short orbits, using
prime-order stabilizer elements to generate their members. The search
was independent of existing code words.

This time I leave all 396 words unchanged (pad with zeros). I found no
compatible weight-13 subset of the old coordinates, but there are 52
orbits of compatible weight-12 subsets, totalling 15876 such subsets.
`z12` contains just one bit mask per orbit. Adjoin any two new points
to such a subset to make a candidate. Select a clique with intersections
at most seven. A sampled greedy approach worked well, but a tabu walk
was better: greedily fill while possible, then insert a candidate
conflicting with just one selected vertex, removing that vertex. Ban
recently removed vertices temporarily; perturb by deleting a fraction
of the clique on stagnation or occasionally at random. `climb.cpp`
tracks conflict counts and the XOR of the IDs of selected conflicts;
when the count is one the XOR gives the unique vertex to remove.

Here this adds 228 words. Finally finish.cpp scans all weight-11 subsets of
the old points in bit-mask order and greedily tries all triples of new
points (in randomized order) on each compatible subset. This adds
35 more words, reaching 659.

`make` repeats the seeded search up to the relevant iteration. To
repeat the previous orbit searches too (GNU C++17, Python 3.10+):

```
g++ -O3 -march=native grpt.cpp -o findbase
python3 base.py group | ./findbase 12000  # the four masks in base.py
g++ -O3 -march=native poolsearch.cpp -o search
python3 base.py | ./search | diff - z12
```
