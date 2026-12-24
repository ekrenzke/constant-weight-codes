### Two affine planes and two extra points

Following the 31-point result I tried more random affine row groups at
larger lengths. Here the two rows are F5², with coordinates low digit
first in base 5. The group has simultaneous translations, exchange of
rows and the linear map with columns (3,1), (4,2). Both extra points
are fixed. `gg52` gives the four actual generators, the first combining
the linear map and row exchange. (All are zero based.)

`search56` (named for the length where I used its LP screening with
PSL(2,8)) enumerates packs of large orbits, testing a fractional triple
packing relaxation on the remaining orbits before attempting a refill.
The first surviving four-orbit core, 1600 words, has LP ceiling about
2060. `haf` throws away the linear generator and walks on the graph of
compatible translation-plus-exchange orbits, using greedy insertions
and swaps. It finds a completion with 460 more words, attaining that LP
target. Mask 14 is the set of retained generator indices as a bitset.
The final script expands and checks the packing. `make` reruns only the
successful profile, not the full scan.

The previous 17-center mixed construction (see 53-6-5) gave 2023 here;
dropping to a single direction of translations in the affine search
only reached 2025 in my short test. Pure translations also gave 2060.
