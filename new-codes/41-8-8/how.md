Extend the 5415 words at length 40 (see `../40-8-8/`) by one point.
Inspired by smaller examples such as 27-8-13, look at replacements
of individual seed words. Direct additions are impossible, but of the
words containing the new point, 63840 conflict with just one old word.
Some pairs can both replace the same word. Stick to trades invariant
under a dihedral group of order 10 (a subgroup of the diagonal PGL with
nonsquares swapping copies, which preserves this code). Gain 100.

`make` uses the trades as a seed, given by orbit representatives (bit
masks), one removal then the additions on each line. `seed.txt` is the
group and seed from length 40 with an extra fixed point; `subgroup.txt`
specifies the two generators of the dihedral subgroup described above.
Search commands:

```
c++ -O3 -std=c++17 pwide.cpp -o pw
c++ -O3 -std=c++17 grow2.cpp -o grow
./pw <seed.txt >cand
./grow cand subgroup.txt 3 <seed.txt
```

`pw` enumerates orbits under the diagonal PSL by starting at a 4-set
and extending it while avoiding any earlier 4-set orbit. It reports
those with few conflicts with the old code. `grow` develops the
relevant one-conflict orbits and breaks them down under the subgroup,
keeping orbits that work as codes, mapping each to its removal orbit.
Pack positive-gain trades (one or two orbits replacing a shared removal
orbit) by iterated randomized partial destruction/regrowth on their
compatibility graph; 3 is its CPU time budget. I also tried subgroups
such as translations of order 19, with lower gains.
