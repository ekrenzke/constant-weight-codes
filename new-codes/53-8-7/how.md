Use the strength-4 OA of cubic polynomials over GF(7), evaluated at
all seven elements; this gives 2401. As in start/56-8-7, add words on
at most three groups of the OA; that is, on at most three x coordinates
in the affine plane. This packing also uses four extra points. The key
was to mix words using the extras and words avoiding them from the start,
and to **swap two extras** when multiplying x by 3 and y by 2.

I searched orbits under both translations and various multiplier pairs
with actions on the extra points. `oamix.py 4` (use python3) enumerates
such actions, up to relabeling the extras. For the successful group:

    g++ -O3 -std=c++17 oamix.cpp -o search
    ./make --search | ./search 8000000 0

As in my 52-8-7 search, `pax.cpp` generates admissible orbits by starting
with a least 4-subset orbit and testing stabilizers. `oamix.cpp` filters
to words meeting ≤3 groups, with ≤3 points per group and ≤2 extra points.
I used short weight-then-degree-ordered clique searches (100000 nodes),
then deeper searches for the most promising groups of size at least 294.
The eight seeds (little-endian bit masks) give 1862 words, all using at
most one extra point. Include the seven whole groups too. Finally, use
extras 50,51,52 (zero based) with a quadruple not contained in any of
the words so far, whose triples are also disjoint from triples used
by words with these extras. There are 147 options. A simple exact cover
search finds twelve pairwise disjoint quadruples, for a total of 4282.

Previously tried extending my 4025 on 52 with a single point (topped out
at 4229), and changing the orbits hitting the extra points while keeping
translation symmetry (got within one orbit). A broader affine sweep not
restricting to three groups hadn't done well at 53 either. This is an
independent construction, not a propagation from 52.
