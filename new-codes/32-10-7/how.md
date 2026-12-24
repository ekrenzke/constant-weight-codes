Partition 32 points into eight groups of four, each labelled by F2²
(digits 0,1,2,3 with addition by XOR). Start with a 32-word additive
quaternary code of length 7 and minimum distance 5. Translate to binary
by taking one point in each of the first seven groups. Two words agree
in at most two positions, and each pair of positions exhibits every
pair of symbols twice. `make` gives five binary generators.

I found this core by searching for eight-group packings with an order-8
translation action: F2³ acting via quotients on each four-group, with
kernel generators 1,1,2,2,4,4,7,7 respectively (three-bit integers).
Orbit clique search with a transversal of the last seven groups gave
64, not 65, but 32 of those words all missed the first group. Moving
that group to the end gave the core. Its subgroup {0,3,5,6} acts
regularly on every group: see the two eight-digit translations in
`make`. Other attempted cores included the size-64 shortenings of
the classical inversive plane and regular pairs of order-16 actions.

Keep those 32 words. The four remaining points are extra colors.
First try full orbits of four new words using one, two or three of
the colors per word. There are 140, 420, 224 possible orbits of
these types respectively; I could get eight compatible orbits in many
ways but could not add a word. So keep only seven compatible orbits
and solve for the last five words without symmetry. That gave 65.

To get 66 I reduced the number of full orbits further, to five,
solving for 14 words without symmetry. I could not get 67 that way.

The new approach: look at a triple of groups among the first seven.
There are four ways to make a six-set out of these groups that is
compatible with the 32 core words, two points per group. I noticed
that in the code of size 66 three triples each used all four ways,
with the four extra colors in bijection with the four six-sets.
Call this a mono family. Some other triples had a similar regularity
with four words using **two** colors each. So I searched for:

* three mono families (24 possible on each triple),
* four double families (72 possible on each triple),
* seven more words (any word with fewer than four extra colors).

A double family starts again with the four six-sets. Pick one of
the three groups. Delete one point there from each six-set, using
each point of that group once, and add two colors to each word.
Keep only families internally compatible. The implementation tests
the deletion condition by XOR, since the original four six-sets
XOR to zero. These families need not share an orbit symmetry.

I canonicalize the mono families under permutations of the four
colors and 672 symmetries of the core (translations and linear
maps preserving the chosen Klein subgroup and permuting the seven
projection kernels). As I add families I update a bitset of remaining
individual words. I skip repeats of this residual problem by hash,
then search the surviving compatibility graph for a clique with
greedy coloring bounds. The successful finish had four more words
with two colors and three uncolored words (sizes 3+4 in two groups).

`make` generates the core and repeats the short search, equivalent to

    g++ -O3 -std=c++17 find.cpp
    ./make --core | ./a.out 7 100000 3

Arguments: total families, node cap per residual clique search,
mono families. The core input masks are shifted up by four bits as
in the original numbering; the masks after WIN use the final numbering,
bit 0 first. The initial discovery used the same set of core words
in a different order.
