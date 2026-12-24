**1179 = 1029 + 84 + 66**. Same affine core as at `found/29-8-8`
(e1f0000 and 8f80da3), with two new coordinates. Use the same
architecture as my `found/31-8-8`, but here I reached the improvement
only by allowing a second displacement in each repair. All words have
weight eight, so we require overlap at most four. Bits are zero-based.

* Core = four orbits under even permutations of four layers of seven,
  times a common affine map of GF(7). Of the 5796 six-subsets that can
  take both new coordinates, anchor 84 permanently: orbits of sizes
  21,21,42 under affine maps coupled to a permutation of three layers.
* For each core slot j list **direct shifts** using one new coordinate:
  replace one point of j, or take any seven old points meeting j in six
  and all other core words in at most four. Filter by the anchor. Thus
  these can replace j without disturbing any other unshifted slot.
* An insertion has to avoid all anchored words. Index core words by
  five-subsets, recording all slots it hits (its blockers). Try shifting
  them simultaneously, one replacement per distinct slot. Screen every
  insertion with a small backtrack, then make a graph of forbidden pairs
  by overlap and pairwise repair feasibility. During search, for each
  proposed independent set, **re-solve the whole repair problem**: shift
  domains are bit masks, and exclusions by insertions and other shifts
  are precomputed. Branch on smallest remaining domain; searches are
  capped and need not recognize all feasible moves.
* Phase one: use only direct shifts. Search insertion sets by tabu
  swaps with zero, one or two conflicts. Focus on insertions needing
  shifts of two or six blockers. For good states freeze the shift
  assignment and fill out with zero-blocker words using at most one
  extra coordinate. These concentrate at least four points in a layer;
  I used four separate capped clique searches, checking compatibility
  of the total result. This ties 1178 (37 hard + 28 free).
* Phase two: allow also **secondary displacements**. For slot j list
  replacements meeting j in six, one more slot k in five, and all others
  in at most four. Test that k has some compatible direct shift. Give
  each blocker of the insertion set all these options too. Add any
  further potential followers k to the repair problem with domain
  {unchanged} ∪ {direct shifts}; allow no further cascading. Bit 31
  encodes unchanged. When branching, skip slots that still have bit 31.
  Choosing a replacement displacing k clears that bit in addition to
  the usual exclusions. Once only skipped slots remain, leave them all
  unchanged. This avoids guessing which followers to activate.
* Start with the 65 insertions, not their shifts. Permit all types with
  up to six blockers. Walk the plateau by one-for-one replacements,
  occasionally dropping a word or restarting from a saved plateau state,
  and trying direct additions first. At iteration 22878 the search
  saved 66 insertions (last 66 lines), touching 76 distinct slots. The
  final 83 shifts include seven with a second blocker and seven induced
  followers. Of these 83 shifts, 63 replace one point, the rest keep six.

Run `./make` with Python 3 and g++ to replay both phases. For the
preliminary orbit search run `python3 design.py 2` in a fresh directory,
compile `layers.cpp` and `orbits.cpp` with g++ -std=c++17 -O3 to `layers`
and `orbits`, then `./layers core28 28` and `./orbits 2 800000`. The
anchor `orbit2_2` (libstdc++ shuffle and sorting) is generated in
`design.py` from its three representatives. I also tried keeping the
insertions cyclic under translations and breaking symmetry on the
shifts alone; neither gave an improvement.
