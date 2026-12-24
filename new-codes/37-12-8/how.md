I searched for 3-packings of 8-sets by imposing symmetry on the points,
**not requiring regular or equal-sized orbits**. Here the group is
AGL(1,5) × C2, of order 40. The 37 positions are four transitive orbits (20 + 10 + 5 + 2).
`make` expands the seed masks using three permutation generators acting on
bit indices, index 0 at the right. The output is sorted. No shortening or
padding.

To rerun the search on the successful group:

    g++ -std=c++17 -O3 act2.cc -o act2
    ./act2 37 41 4 500 < g40

The arguments are min length, max length, max number of point orbits,
and per-action soft CPU budget in ms (raised here vs the sweep to allow
for slower machines). There is also an overall soft cutoff. The group
file is a multiplication table. To construct it, element `10*i+2*a+b`
represents `(x -> 2^i x + a, b)` with i mod 4, a mod 5, b mod 2.

Enumerate all subgroups H by adjoining one element at a time and closing.
Each H up to conjugacy gives a point action on G/H. Combine actions with
repetition, pruning some equivalent combinations via automorphisms of G.
Only consider combinations on which the action is faithful. For each, we
want whole orbits of blocks (weight-8 words) as candidates for the code.

For speed, first form subsets on each G/H separately, up to translation;
prune a partial subset if its overlap with a translate is at least three
but incorporating the translate to make the subset invariant would force
an earlier point or go past size eight. Combine the subsets, allowing
relative translations, tracking how many points we have in common with
the translate by each g using bit sets of group elements. Overlap at least
three forces g into the stabilizer; discard if this fails. Thus each
surviving orbit individually forms a code. Search for a weighted clique
of orbits, checking compatibility of a representative with the entire
other orbit, and using the sum of remaining orbit sizes as an upper bound.

I tried many other groups including cyclic, metacyclic, and products with
abelian groups (see tried.md). The earlier approach requiring transitivity
on blocks didn't work. Restricting to regular layers plus fixed points also
missed this improvement.
