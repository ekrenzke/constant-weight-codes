3588 = 14*253 + 2*23 suggested the order-253 group and then
PSL(2,23) on 24 positions, fixing the rest. Run ps23.py, then
./tab8 26 13 3588 10000 1 <ps23.6072 (build the C++ with g++ -O3
-march=native). My five orbits match 3588 at length 26. lift26 adds
one coordinate and takes all 506 free words on it, matching 4094.
No free addition or two-for-one swap, nor did a two-blocker with
two single swaps work. Instead local27 takes one prospective word
per orbit. For every word blocking it, try replacements compatible
with all other original words. Forward checking found a simultaneous
replacement of 22 blockers for starter 20479.
Then multi27 found 105 representative trades. union27 takes random
images under PSL and packs compatible trades with disjoint removals.
Four fit initially. Restricting to the two shortest patterns, five
fit, replacing 60 words by 65.
Finally dfs27 fixes the first image by symmetry and branches on compatible remaining trades. Eight fit, giving 4102. make redoes this search.
