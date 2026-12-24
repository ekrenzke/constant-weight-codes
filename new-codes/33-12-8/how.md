Four copies of Z/8Z plus a fixed point. I looked for codes invariant under
adding one simultaneously in all copies. These six orbits have sizes
8+8+8+8+4+1, including one full orbit using the fixed point. Run ./make
to expand from the six base masks (least significant bit on the right).

To redo my search:

    g++ -std=c++17 -O3 reg.cc -o reg
    ./reg 33 37 300 < c8

The input is order, group name and group multiplication table. Arguments
are length, target size and a generous soft stop time (CPU seconds). The
same program lets me try other small groups with their own input tables.

The idea is to search by weighted cliques on orbits but **normalize the
first orbit**. In each regular layer choose a subset up to independent
right translations, as the group acts from the left. Sort layers and
also identify shapes up to group automorphisms. All of this preserves the
intersections with translates. Reject a shape as soon as any translate
is distinct but has at least three points in common. Expand each surviving
shape out to all its orbits (taking account of any fixed points as well).
For each shape as starting shape, pick just its first orbit. Then use
depth-first search over all orbits of this and later shapes, keeping only
those compatible with every orbit selected so far. To test compatibility,
compare one block of the new orbit with all blocks of the other orbit.

I also got 37 using the quaternion group, but not a further improvement;
other groups tried include the dihedral and elementary abelian groups of
order eight. Neither these nor a block-transitive search (see tried.md)
beat 37. Not obtained by padding or shortening.
