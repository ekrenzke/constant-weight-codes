First I built a 5719-word length-43 code by weighted clique search on orbits under x ↦ x+1, x ↦ 9x mod 43. I got the idea from factoring the table sizes (5719 = 19·43·7) and the standard orbit-packing method: each 4-subset can occur at most once. A valid 6-set orbit uses whole 4-set orbits, so check multiplicities, then search for disjoint collections of these rows.

Instead of keeping the whole affine group when extending, I kept just translations and searched again over compatible orbits on adding a point. Commands in the search directory (g++ with libstdc++):

```
g++ -std=c++17 -O3 exact.cpp -o exact
g++ -std=c++17 -O3 append.cpp -o append
./exact 43 43 9 5720 out43
./append 44 43 43 out44 9999 <out43
```

Length 44 adds 14 translation orbits to my length 43. Keeping full multiplier groups of order 14 or 21 on 43 plus one fixed point had only tied 6020. The Python `make` uses orbit representatives from the search to avoid depending on tie ordering of `std::sort`.
