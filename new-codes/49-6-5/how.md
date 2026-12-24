### Keep six orbits, then forget all symmetry

On the plane over F7 take translations and quarter turns, as suggested
by 9e2ace0. Keep six orbits of 196 five-sets. A candidate for addition
is any individual five-set with none of its ten triples used. There
are 2009 such candidates for the six starters in `make`. Local search
packs 444 of them: thus 1176 + 444 = 1620. This is not a shortening or
extension of another entry. I don't know an earlier source for it.

Search recipe (g++ -O3 -std=c++20 for all programs):

```
./s49 49 6 4 7 >t49
cut -d' ' -f3- t49 | ./price 49 1618 4 7 0 >p
awk 'NR==FNR {if($2==0)b[$1]=$5;next} FNR in b {$2=b[FNR];print}' p t49 | sort -k2,2nr >u49
./free 49 49 500000 1800 7 1 <u49 >trials
```

* `s49`: enumerate cliques of six internally and mutually compatible
  full orbits (no common triple), reducing the first orbit by
  symmetries. I screened 2,454,265 cores. For each, approximately solve
  a small fractional packing LP on the remaining five-set orbits.
  The variable measures total added blocks in the orbit divided by 196;
  each covered triple costs one unit in the corresponding triple orbit,
  which has capacity one (relaxing the short orbits). This is a search
  heuristic only. Keep scores at least 1617.9; 1240 survived. Each line
  gives core number, score, then decimal masks for the six starters,
  each expanded into four translation-orbit representatives.
* `price` repeats the screening with short triple orbits weighted by
  their relative sizes. 68 survived. Seven full orbits instead of six
  had produced nothing promising in this screen.
* `free` tries to complete each surviving core with the symmetry dropped
  (idea from d0a31f6's extensions; same program as in 47-6-5). Randomly
  fill until maximal, then kick in a candidate, preferring just one
  conflicting triple and a low last-removal time. No need to preserve
  any symmetry. Core 498420 scored 1666 fractionally and reached 1620
  integrally. Several runs with this core alone also reached 1620,
  hence the shorter recipe in `make` with a fresh random seed stream.
  Each output line from `free` shows a new maximum: core number, size,
  core masks, colon, then masks of individual additions.
