### A mixed-layer construction on 17 centers

The 11-center matching in my 35-6-5 construction suggested trying a
prime p ≡ 2 mod 3 with p centers and 2(p+1) outside points. The outside
points are pairs (x,y), with x in the field or ∞, y = 0 or 1, encoded
as 2x+y with ∞ = p. Here p = 17. This note covers both 53 and 54.

* All-center blocks: find a cyclic Steiner 3-(17,5,1) by a small clique
  search (68 blocks, four orbits; see `center` in `make`).
* Each center i is in 9 blocks with four outside points. They use both
  copies of x and x' for the nine pairs (i,∞) and (i−j,i+j), j=1..8.
* For each pair of centers, partition the outside into 12 triples,
  adjoining the two centers to each. For each center we need the 16
  such partitions through it never to reuse any outside pair, including
  those used in the preceding nine blocks. This would be tight since
  16×36+9×6 = 630. The outside triples also must not repeat.

`mixed.py` searches for the third layer. Impose simultaneous affine
symmetry x ↦ ax+b on centers and outside labels, preserving ∞, switching
its two copies iff a is a nonsquare. Also allow a simultaneous exchange
of copies at all labels. The center pair (−1,1) therefore suffices:
select orbits of outside triples under its stabilizer (negation and
the global exchange). Use exact cover on the 36 points and on outside
pair classes relative to center −1 (translate it to zero and normalize
by multiplication). Reject pairs reserved for the preceding layer and
reject repeated outside triple classes, including repetitions internal
to a full orbit. The first solution, four starters, gives 1632 blocks.
Every block is checked in the final code independently of the search.

### Separate pure codes, overlapping in one point at 54

The mixed layers have 1785 blocks. At length 53 add the 68 all-center
blocks directly. At length 54 adjoin a point shared between the pure
codes. For the center code use d0a31f6's trade idea from 28-6-6 on
my cyclic Steiner system: insert one more all-center block, resolving
each of its ten triple conflicts by moving a position in the conflicting
old block to the shared point. Backtrack so no two changed blocks use
the same old pair (`extend_center`). This gives 69 blocks. Pure codes
on the two parts cannot collide since they share at most one position,
and all-center blocks have at most two points in any mixed block.

### Pure outside search

At length 53 the outside has 36 positions, and at 54 it has 37 counting
the new point (bit 36 in the search; bit 53 in the final numbering).
Try translations and an involution: for 53 exchange copies and negate
finite labels; for 54 just exchange copies. The common extra point is
fixed. A single-generator search got me 344 pure blocks at 53 and 391
at 54 using the multiplier 3 and translations respectively; two-stage
refill was much more effective, especially for the 54-point case.

`screen.cpp` does a bitset clique search for a partial code from whole
orbits compatible with the mixed blocks. At each leaf keep the remaining
possible orbits (including those that cannot be used whole) and screen
with a packing LP: the variables are numbers of blocks from each such
orbit, capacities are remaining triple-orbit sizes, coefficients are hits
on each triple orbit by one representative. Only a floating heuristic;
this gives no certified upper bound. To run this part of the discovery:

```
g++ -std=c++17 -O3 screen.cpp -o screen
./make --pool | ./screen 9 2000000000 10 345 >leaves  # at 53
./make --pool | ./screen 8 2000000000 43 403 >leaves  # at 54
```

The successful leaves, identified by the hex masks embedded in `make`,
were line 4 at 53 and line 399 at 54 in my runs. The input parameters
are number of whole orbits, node cap, profile identifier and threshold.
At 54 I initially aimed to add 403, before using the trade at the center.

To complete the leaf break symmetry, keeping just the involution at
54 or none at 53. Build a graph of conflicts between possible additions
and search for a large independent set. Grow a maximal independent set;
evict the neighbors of a random vertex of low conflict count, insert it,
refill greedily, and occasionally restart. This is the same method I used
at 35, first applied here in C++ for screening the leaves and then in
Python with seed 0 in `make`. Totals for the outside:

* 53: 9×34 + 42 = 348, total 2201.
* 54: 8×34 + 2×65 = 402, total 2256.

Both are independent refills rather than obtained by shortening or
extending one another. `make` alone suffices to regenerate from the
starters and seed.

Finally replace two words by three, raising 2256 to 2257. Compile
`duo65.cpp` with g++ -O3. Pipe `./make --before` to it. It indexes
all one-conflict words by blocker, then for each two-conflict word
checks whether a word from each blocker list fits alongside it. It
prints length, two deleted rows (one-based), three new bit masks.
