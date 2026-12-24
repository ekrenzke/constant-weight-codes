PSL(2,11) on 55 points gives a useful start. I got this action while
trying small-index subgroups as point stabilizers, up to conjugacy;
the points are cosets of an order-12 subgroup. I also tried shifts and
multipliers, multiple copies of smaller linear groups' actions, and
nonabelian regular groups extended by automorphisms. Full PSL symmetry
alone gave only 1045, so I tried completing a large partial solution
instead. `g++ -std=c++17 -O3 all55.cc && ./a.out < search55.in` prints
the large solutions found under the group (size >=990, then a summary).
Input is n, stopping threshold, seconds, seed, generator count, then
generators on coordinates numbered from 0. The program generates orbits
of sextuples avoiding repeated triples and searches sets of them having
disjoint triple orbits, trying heavier orbits first. Use the four orbits
on the first line, size 990 in total, given by representative bitmasks.

I kept this partial solution as in my 55-8-6, without its completion,
and added two points. Tabu search with cyclic symmetry of order 11 (the
first generator of search55.in, fixing both new points) repeatedly
yielded extensions of size 209. Neither various other subgroups nor
breaking symmetry to try small trades on this layer beat that. In fact
209 is the most possible with the core: the compatible 4-,5-,6-sets
on the old points all lie in 165 groups of size 7 and eleven stars of
size 10. Find these as unions of the connected components of compatible
6-sets under single point changes and verify by enumeration. `make`
expands them by symmetry. Each group, extended with the two new points,
admits at most one sextuple; each extended star at most four (five
sextuples in twelve positions have at least 24 pair intersections
counting multiplicity by convexity, but could have at most 20).

So I changed the core, adapting the substitution trick I investigated
with Steiner designs at smaller lengths. Search for five old points
meeting few core words in triples; adjoin the first new point to that
five-set, and replace one point of each offending core word (three of
them here) by the second new point. Gain one, but now have to make
up the entire 209. I kept the 44 star words of a compatible cyclic
tie and globally repacked the 165 other groups via SAT. For each take
all six-subsets of the nine positions not yet conflicting and require
at least one. Binary negative clauses forbid simultaneous selections
sharing a triple. `make` expands the cyclic tie, changes the core and
replays SAT choices by smallest remaining domain (`hints` stores the
index in that domain when not forced), verifying all triples.

Search steps (C++17 -O3 -march=native):

    ./make --core > P55.0
    for k in 4 5 6; do ./out6 $k < P55.0 > pa$k; done
    python3 gen57.py 57
    ./genstart 0 20 1000000 < F57 > gs57
    ./make --search > gb
    mkdir sat57
    ./sx

`gen57.py` makes the cyclic orbits and sorts valid ones first.
`genstart` searches sets of 20 valid orbits by tabu (remove one with
high conflict count, insert one with low count and forbid immediate
reversal). When only one pair conflicts it prints the two ties; `tie`
is line 44 of gs57, omitting the `19:` prefix. `order` recovers the
historical group order by indices into the sorted masks. `sx` tries
substitutions and bounded backtracking on the remaining groups, exporting
CNF for hard cases. I used CaDiCaL (default settings) on sat57/a1.cnf
in run-apart, saving output to sat57/a1.cnf.log. Use
`python3 extract57.py sat57/a1 | ./make --encode > hints`; there may
be different models. Normal `./make` needs only Python 3.

Having reached 1200, I then tried adding another five-set the same way,
without changing the star words or the previous substitution. I limited
the initial disruption to 12 of the 165 chosen group words. `g2` finds
candidate trades; `g2x` filters domains by arc consistency, i.e.,
repeatedly deleting any word incompatible with every choice in some
other group. Rank by product of remaining domain sizes, generating CNFs
as before. Time-limited SAT calls (3s each) weren't enough on the top
plans, but `gt` solves the first one (index 128) via tabu search in
42356 steps. It keeps one choice for each of the 165 variables and at
each step changes a choice involved in a conflict by minimizing total
conflicts (with random tie breaking and tabu tenure), preferring the
previous solution as a starting point. Run after `sx`, using `first`
(hints for size 1200) to force the exact starting model if needed:

    ./make --first | python3 recover.py sat57/a1 > sat57/a1.cnf.log
    for x in g2 g2x gt; do g++ -O3 -march=native $x.cc -o $x; done
    bash impg sat57/a1 g2d 12 900000
    python3 extract57.py g2d/a128 | ./make --encode > hints

For 1202 I changed the 44 star words too. Four sextuples on twelve
points require every point exactly twice and every pair of sextuples
meeting in exactly two. Enumerate such structures on one star and
translate to all eleven. `st57` tries 86400 candidates (both new points
in the same pair of words, hence one word using neither), ranking by
product of remaining domain sizes. `gg` enumerates five-set trades as
above with these star words fixed, then `bm` beam searches combinations
of trades, retaining high domain product after arc consistency. It keeps
up to 600 states per depth, identifying cyclic copies, and extends with
any of the top 2000 trades affecting at most three core words. `bx`
exports CNFs; `gt` needs only 75947 iterations for the first one, this
time with no starting solution. Starting with `P55.0` and `gb` above:

    for x in st57 gg bm bx gt; do g++ -std=c++17 -O3 -march=native $x.cc -o $x; done
    ./st57 > st57.out
    bash starun 1 3 50 1000000
    (cd st1; python3 ../decode.py 3 0; python3 ../extract57.py bt3/a0 | ../make --encode > ../hints)

Use the displayed trades as `caps` and fields 2,13,24,35 of line 1 of
st57.out as representatives in `fixed`. The old 1200 and 1201 hint
encoding commands would need the old `caps` and `fixed` (omit the new
`else:` block in make for 1201).

To go from 1202 to 1203, allow each star to rearrange independently,
respecting the double (the word with both new points, fourth orbit
above). Stars meet in just one old point, so cannot conflict with one
another except via the doubles. Each rearrangement only has to satisfy
the four substitutions, i.e. the fixed words, and coexist with the
choices from the 165 groups. `ag` builds a conflict graph on the
resulting 176 domains and runs the same kind of tabu as `gt`. `make`
now uses the new caps and fixed doubles, with the first eleven `hints`
selecting a configuration per star in order of star mask. Thus for
1202's encoding above one would need to skip the star configuration
step too; only the final 1203 encoding is needed. From `st1` above:

    ./bm 3 2000 600 4 <plans0
    g++ -O3 -march=native -std=c++17 ../ag.cc -o ag
    head -40 bm4 | ./ag 4 300000 0 >ag4
    python3 ../decode.py 4 13
    ../make --encode <ag4 >../hints

The tabu hit was on line 14 (index 13), step 254603.
