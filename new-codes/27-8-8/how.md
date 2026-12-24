I extended my heptad repair method from (26,8,7) to the extended
Golay octads. Add two 12-word orbits of six old positions plus two new
ones, cycling all three new positions. For each old octad meeting a new
word in five, replace one OR two positions by new ones. The two-position
option made the difference: singles alone failed for orders 11 and 12.
Use arc consistency and backtracking on orbits of repairs. Order 11
also worked (781), order 15 didn't give a pair.

make reruns the search. perm12_0 lists the images of 1,2,...,2^23
under a Golay permutation found by composing the order-five permutation
in 26-8-8 with shifts of the first 23 positions in a random walk.
