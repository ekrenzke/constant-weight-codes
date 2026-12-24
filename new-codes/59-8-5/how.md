# A(59,8,5) = 165

Run `./make` with Python 3 and g++ (C++17). This repeats the search
from the beginning. No input is needed. The answer is optimal because
each point occurs in at most floor(58/4) = 14 blocks, and 59·14 < 166·5.

## Group and types of blocks

We need 58 points of replication 14 (two neighbors missed each), and a
special H of replication 13 (six missed). I looked for a 2-group action
with many regular orbits. Elementary abelian groups seemed particularly
suited to the successive-coordinate trick that worked at length 53.
Also, every internal pair in a regular orbit is itself in a short orbit,
so the full block orbits must be transversal. This makes for a small
set of possible multiplicity patterns.

Take G = F₂³, written as integers 0 to 7 with XOR, bits (a,b,c) from
low to high. Point orbits in order:

* Six regular orbits R₀ to R₅, each acted on by translation in G;
* three doubles B₀,B₁,B₂, translated by b, a, a+b respectively;
* H, fixed;
* a quartet A, translated by (a,b).

Use a fixed block H+A, so H misses all doubles. The two points of each
B also miss one another. To cover remaining pairs among these small
orbits take three **Y rows**, indexed by i = 0,1,2. Each is a representative
of four blocks: take point 0 of A, one point of each B except Bᵢ, and
0,4 in Rᵢ. Choose opposite bits on the two occasions each B is used.
Thus every A–B pair and every pair between distinct doubles occurs once.

I specialized the rest of the search to these types:

* **Z rows**, orbits of four blocks, with H or one B point, and two
  internal pairs, one in each of two distinct R's. They must have the
  same nonzero difference d fixing the chosen small point.
* Full rows, orbits of eight blocks: either five R's or four R's plus
  one small point. Take five rows of five R's, five with A, and m more
  with H or B (called extras). Try m = 1,2; then there are 18−2m Z rows.

## Finding orbit plans

Think of a pair Rᵢ–Rⱼ as having eight slots, one per possible difference
in G. A full row using both takes one slot, a Z row takes two. Internal
pairs in Rᵢ have seven directions, one taken per incident Y or Z row.
Take A's two missed neighbors per point in a single slot with R₃. Hence
A needs four full rows at each R, minus one at R₀,R₁,R₂ (Y rows) and R₃.
In particular the five A rows can be described by their **omitted**
pairs on six indices; these form a multigraph of degrees (2,2,2,2,1,1).

Let yᵢ = [i < 3], eᵢ count extras containing Rᵢ. Each Rᵢ must use one
slot with H and two with each B, so there must be 7−2yᵢ−eᵢ Z rows at i.
Thus sᵢ = yᵢ+eᵢ internal directions are unused. The leave between R's is
another multigraph of slots, of degrees 2−sᵢ−[i=3]. To bring replication
to 14, the five pure full rows must omit each i exactly
2−2yᵢ−[i=3] times. Now if pᵢⱼ counts omitted pairs ij in the A rows and
extras combined, the number of slots left between i,j before placing Z
or inter-R leave edges is 4+m−sᵢ−sⱼ−pᵢⱼ, by inclusion-exclusion.

`tm8.py` enumerates these multigraphs, then splits the Z edges by small
point orbit with the required degrees. This gives 409 plans, all m=1.
`col8.py` colors Z edges by d, distinct at each vertex, avoiding 4 where
Y used it and respecting the B kernels. The list has 2196 colored plans.
The first hit is at index 10, on plan 6 (zero-based).

## Three-stage binary lift

`e8.cc` assigns actual coordinates. For a Z row with regular pairs
{0,d} and {w,w+d}, its two slots between R's are w and w+d; choose w
modulo d. The B–R slots are given by applying the corresponding linear
functional to the regular point and adding the B bit. For A–R, we use
the first two coordinates. Introduce variables also for the missing slots,
so the goal is to make every list a permutation. This enables several
rounds of binary linear elimination:

1. Impose all B constraints, and XOR zero over each eight-entry R–R list
   and four-entry A–R list. Search b coordinates first, requiring exact
   balance. Choose a basis greedily so balance checks become available
   with few new variables, using just within-list differences.
2. Given b, enforce balance of a in each half-list. This gives linear
   parity constraints again (two out of four, or one out of two). Test
   the remaining nonlinear conditions after elimination.
3. Each R–R list now has two occurrences of each (a,b). Requiring the
   c coordinates in each such pair to differ is purely linear.

`expand.py` applies the group and checks that there are 165 blocks and
1650 distinct pairs before printing. Earlier searches by direct exact
cover of pair orbits (including cyclic and quaternion groups) ran into
large trees even at the short-orbit stage; I also tried partial cyclic
constructions and examined labeled transversal designs without success.
