Take SL(2,5) acting on the 40 cosets of an order-three subgroup, as
in found/40-10-8. Fix point 40. This isn't an extension of that code:
I found no word with at most three conflicts at 40, and trying to
add words through the new point in small trades got only 414.
Instead I restarted search to collect *all* symmetric cores of at
least 360 words on the first 40 points. That gave 704 cores, including
322 with exactly 360. One of these has three full 120-orbits and
admits 1245 individual additions, of which 1160 use point 40. I found
a compatible set of 63, drawn from six partial orbits, by local search.
The resulting 423 also beats the previous 421 (cyclic-affine core
with partial-orbit fill by 21a3fb1).

`make` takes a mask for each orbit with bit j selecting the j-th word
in increasing numeric order (zero-based, bit i of a word = point i).
−1 means the entire orbit. `I40` has five header numbers (ignored),
then two generators as permutations 0..39 from the length-40 search.

To repeat the search on this host:

```
for p in all40 ext41 ls41; do g++ -std=c++17 -O3 -march=native $p.cpp -o $p; done
./all40 < I40 > C40
./ext41 < I40 > RE41
python3 scan41.py | sort -nr | head
awk '$1==220' RE41 | cut -d' ' -f2- | ./ls41 123 26000 | tail -1
```

`all40` indexes the orbits on 4-subsets and packs compatible 8-subset
orbits by DFS. `ext41` uses the same 4-subset index to find surviving
cores for each 7- and 8-subset orbit; a bitset for each 4-subset orbit
allows parallel screening. Append the new point to each surviving
7-subset. `scan41.py` samples one core per profile (size and numbers
of surviving 7- and 8-subsets); `ls41` maintains an independent set of
additions with buckets by number of conflicts. Greedily add free words,
seek a pair replacing the same word, else swap, perturb, or restart.
The last command recovers the additions in hexadecimal. If sort order
differs, use the zero-based index of the row of C40 with seeds
46207392, 21763208 and 136727041, in any order, instead of 220.
