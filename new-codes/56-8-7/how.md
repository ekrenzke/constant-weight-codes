Brouwer suggests a strength-four orthogonal array: take the 4096 cubic
(or lower degree) graphs over GF(8), evaluated at seven arguments. Then
add words split 3+2+2 across groups: each meets each graph at most three
times. Also use one seven-set entirely inside each group.

I tried translations and cyclic actions (see tried.md), then changed to
quaternion multiplication within each group: only one involution, so
fewer pairs fixed. Couple the cyclic permutation of the three quaternion
axes with doubling the group number mod seven, and allow shifts of that
number. The resulting group has order 168. `g++ -O3 -march=native beam.cpp
&& ./a.out 0 2 11` gives the eleven orbit representatives (last eleven
lines), using disjointness of orbits of four-subsets as the clique test.
Plain DFS stalled at ten. Biasing the first five choices toward large
remaining candidate sets and then searching exactly reached eleven.
