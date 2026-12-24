Start as in ../57-8-7, with 4096 cubic graphs, seven internal words,
and ten orbits of 168 on the 56 points. This is a separate search,
not an extension of my 57. Find three disjoint layers of orbits of
six-sets (one for each extra point); require intersection at most
two within each layer and at most three across layers. I used
`./many 0 2 | ./fall 0 2 3 2520` with the C++ programs in ../57-8-7.
The successful core is number 157329, with 952 layer words (`seeds`).

I missed with layers alone, and also with greedy extensions of
smaller cases. To screen thousands of layer packings, `./lim 0 2 3`
on fall's output estimates remaining room: fractional packing of
orbits against unused four-subset capacities, plus at most 14 words
using all three new points. That exposed this very promising case.
`make` develops the seeds and repeats just the final stage:
plus.cpp lists individual candidates and tx.cpp uses a seeded tabu
search on all 1344 candidates together, for 116 additions. The first
version separated out words
using all three and got 115. All programs used GCC/libstdc++, -O3 -std=c++17.
