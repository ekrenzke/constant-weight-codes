Start from S(4,6,27), the 1170-block design I found with AGL(1,27)
acting on the old points. (Same start as in 28- and 29-6-6, not a
shortening or extension of either final code.) Call the three new
points colors. Choose an old four A, a point p in A, and a color j.
Modify the unique old block B containing A by replacing p with j.
Now we can add A with the other two colors. The two edited words meet
in three positions, and both work with every unmodified block other
than B. So we only have to check that no B is edited twice and the
edits are mutually compatible.

I took edits in orbits of the 27 translations of the additive group of
GF(27). For each color j I want two orbits (54 fours), no shared pairs
among the fours and no shared triples among the modified blocks on old
points. This amounts to finding Sidon fours with disjoint differences
and checking triples. Between edits with different j, every comparison
on old points except modified/modified must avoid shared triples.
I found all pairs of orbits for each j, then searched for triangles in
their compatibility graph. 1430 triangles, of which 182 leave a common
unused direction among the differences of the fours. Add the nine
parallel lines in this direction, each with all three colors. They work
with all the fours by the direction condition and no modified block on
old points contains any line (else a translate shares its triple).
Thus the gain is 6*27+9 = 171.

```
g++ -O3 -std=c++17 clique.cpp -o cl
./cl <28.in
g++ -O3 -std=c++17 t1.cpp -o t1
./t1 <27.in >t1.out
python3 dirs.py | head -1
```

As for 28-6-6, the last three masks from cl are design reps (drop
fixed point 27 to get 27.in). The final Python output is a zero-based
triangle number followed by six (A,p) pairs in order by color and the
common direction. Masks use point zero as the low bit. Large affine
orbit searches on the full 30 points had reached only 1170.
