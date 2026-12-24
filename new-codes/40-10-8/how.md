Use SL(2,5) acting on the 40 cosets of a subgroup of order three.
The generators in `make` come from the matrices [1,1;0,1] and
[0,-1;1,0], acting by left multiplication. Develop five seeds under
them to get orbit sizes 120,120,120,40,5, making 405. Not a shortening
from another entry.

Earlier I reached 361 using a cyclic group on 38 points with a
multiplier of order three, swapping the last two points on odd
translations. Relaxing the symmetry for some additions got 387. I
found the present action by generating coset actions of small simple
groups and extensions, including SL(2,5) and SL(2,7), after trials
with abelian and metacyclic translation groups. In fact I first tried
this action with extra points on 46 and 47; it worked better here.

To repeat the successful search:

```
g++ -O3 -std=c++17 search.cpp -o search
./search <input.txt
```

Input starts with length, target (stop on this solution), shuffle
seed (zero for decreasing representative order), generator count and
normalizer count, then generators and normalizers as zero-based lists.
The last output line gives size then starters as bit masks with bit i
for position i.

Enumerate orbits on weight-eight words using that the four highest
positions of a maximum representative must themselves be a maximum
representative among four-subsets. After internal compatibility checks
there are 47,024 candidate orbits. Search for cliques of compatible
orbits (those covering disjoint orbits on four-subsets), by decreasing
orbit size. The first representative must be maximal also under the
normalizers given. No optimality claimed.
