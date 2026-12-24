### Seven extras over a weak 32-point core

I first reached 3966 by a two-point lift of the 3240 code at 37.
This improves it by adapting the construction from `found/37-6-6`
directly. Take the translation group on F2^5; adjoin multiplication by
x on the low three bits thought of as GF(8) mod x³+x+1, simultaneously
cycling seven extras. Generator sets on 32 and 39 points are `o732`
and `o739` (images of 0,1,...). The group has order 224.

* On 32 points, search for at least five compatible full orbits of
  weight-six words by bitset clique search, pruning some symmetries
  of the first choice by field squaring and changing basis on the
  high two bits. Even five orbits, 1120 words, proved useful!
* Add full orbits using one extra per word, aiming for 13 full orbits
  in total. An independent cyclic shift of the seven extras can be
  used to reduce branching. Here we have five old and eight new orbits.
* Add orbits of size 56 using two extras apiece; each word uses an
  affine plane in the original 32 points. Group these candidates into
  three classes by the cyclic distance between extras. A tabu search
  suggested 21 orbits; `p3` searches by clique backtracking for 21,
  trying the classes in all six orders and assuming we choose weakly
  decreasing numbers of orbits in that order. The result is 4088.

Search commands, compiling each C++ source with g++ -std=c++17 -O3
-march=native to the shown names:

```
./oc32 0 200 5 1120 X <o732 >cores  # from o732.cpp
cat o739 cores | ./sx 13 >full
cat o739 full | ./p3 21 >all
tail -n+2 all | head -1 | cut -d: -f2 >orbits
```

`make` develops the representatives (decimal masks, LSB first) and
adds three words having five extras, with disjoint pairs of omitted
extras and distinct old points. Each meets any orbit word in at most
three places. This gives 4091.
