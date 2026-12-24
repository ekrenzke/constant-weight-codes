**1379 = 1029 + 252 + 102 − 4.** Extend the 28-point core used in
`found/29-8-8` (thanks e1f0000 and 8f80da3) by three points at once,
not by extending the 29-point result. Bits are numbered from 0. The
distance condition for two weight-8 words is overlap at most four.

1. Write the old points as four layers of size seven. `design.py`
   constructs the core from four masks, acting by even permutations of
   the layers and a common affine map over GF(7).
2. There are 5796 six-subsets that can be combined with any pair of
   extra points without conflicts with the core. I looked for compatible
   orbits by clique search, trying translations together with a scalar
   coupled to layer and extra permutations. **Anchor** 84 words per
   pair of extra points (in total 252) permanently. Each 84 is three
   orbits of sizes 21,21,42 under the 42 affine maps coupled to a
   cyclic permutation of three layers. This large symmetric chunk
   is much easier to build separately than by local improvements.
3. Following the simultaneous shift idea of `found/29-8-8`, allow each
   core word to stay put or change to use a single extra point.
   Include replacing one of its points, **and** all seven-subsets
   meeting just this core word in six and the rest in at most four
   (504 special options before choosing which extra point). Filter
   by the anchor. Every remaining shift conflicts with no other
   unshifted word. For each possible further word (insertion),
   can we put it in by moving the core words it hits to shifts?
4. `generate.cpp` screens all insertions using an owner index
   on five-subsets to identify blockers and a capped backtrack on
   their possible shifts. I first used tabu search on the resulting
   insertions with a constraint solver for the simultaneous shift
   problem. This reached 1377. Restricting the shifts and insertions
   to be cyclic under translations gave only 1365 in my capped search.
5. **Relax the requirement to save every core slot.** Make *one graph*
   on the union of the 1029 core words, their shifts and the screened
   insertions: 5997 vertices, adjacent if overlap is five or more.
   `search.cpp` searches for an independent set, maintaining pools of
   vertices conflicting with zero to three chosen words. Add from the
   first nonempty pool with a non-tabu sample, removing neighbors and
   banning them briefly. Prefer old, low-degree vertices with some
   noise; restart periodically, sometimes from a subset of the best.
   With seed 736 the best at step 18309465 has 1127 words: 900 core,
   125 shifts (108 retaining seven old points, 17 retaining six), and
   102 insertions (27,52,1,22 using 0,1,2,3 extras). Four slots are
   sacrificed. Output is 252 anchors first, then the 1127 in search order.

Run `./make` with Python 3 and g++ to generate from orbit representatives
and the tabu seed, stopping at the successful iteration. To redo the
preliminary anchor search in an empty directory, use `python3 design.py 3`
then compile `layers.cpp` and `orbits.cpp` with `g++ -std=c++17 -O3` to
`layers` and `orbits`; run `./layers core28 28` then `./orbits 3 800000`.
`orbit3_2` is the double-extra anchor (libstdc++ shuffle and sorting;
`design.py` stores just its orbit representatives for portability).
