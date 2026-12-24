A(18,6,5) ≤ 71. The entry on the live table still reads 69–72.

Every triple lies in at most one block. A pair is full if it occurs
five times, so lies in exactly one uncovered triple. I claim that if
there are at least 72 blocks, we can find a point a in at least 20
blocks and an uncovered triple abc with ab and ac both full.
Indeed, a point in 21 blocks has at least 16 full pairs incident to it
but just 10 uncovered triples on it, which suffices (and 22 blocks is
impossible). Otherwise every point must occur 20 times. Then at least
108 pairs are full, and there are only 96 uncovered triples.

Five blocks on ab partition the 15 points outside abc into five rows
of three. Those on ac do the same for columns. No two points can be
in both the same row and the same column, so draw the points as 15
cells of a 5-by-5 board. Its holes form a 2-regular bipartite graph;
up to relabeling, either a 10-cycle or a 4-cycle and a 6-cycle.

There are at least ten other blocks on a. Each selects four cells
in distinct rows and columns, and no two selections can share more
than one cell. There are 95 or 96 allowed selections respectively.
In both graphs of compatible selections, kernel-checked clique search
excludes ten mutually compatible vertices, even after accounting for
symmetry. No symmetry of the code itself is assumed.

Build with Lean 4.36 and Mathlib, using CWBounds.olean and the current
folder on LEAN_PATH. Copy solution.lean and the files named below from
bounds/lean (other than solution.lean) to the build folder:

    for n in Grid18 Global18 Reduce18 Norm18 CliqueDFS18 CliqueSym18 CliqueG318 CliqueG518 CliqueMap18 Clique18 solution; do
      lean -j1 -o $n.olean $n.lean || exit 1
    done

The last command prints the axioms of solution. The files include the
complete computation; no C++ search or external certificates are needed.
