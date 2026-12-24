# A gap for 4-set packings

Prove A(47,8,7) ≤ 5093, with n=47, k=4, w=7, t=11, r=99, m=759. This extends my triple packing deficit argument (see 29-6-5) to one more level.

Distinct blocks of size 7 have intersection at most 3. Thus 4-sets occur at most once. For triples, pairs and points, let f(ija), e(ij), d(i) denote t, r, m minus the number of containing blocks, respectively. Here n−3=4t, (n−2)t=5r and (n−1)r=6m. Thus 4f(ija) counts uncovered 4-sets through ija. We have ∑a f(ija)=5e(ij), ∑j e(ij)=6d(i), D:=∑i d(i)=nm−7·(#blocks), and all deficits nonnegative. Throughout, tuple indices are distinct. Assume D≤17.

Let Uij be the set of a with f(ija)>0. Form a graph with edges e(ij)>0 and support S={i:d(i)>0}. Every a in Uij is adjacent to both i,j and brings 4f(ija) further members of Uij (the uncovered fourth points). Thus |Uij|≥min(5e(ij),9): either all its weights are one, or there is a weight ≥2. Call support points with d=1 low, others high.

* Any e≥2 forces degree ≥10 at each endpoint, so all low points have degree 6 with simple edges. For a low i and its neighbor j, Uij is thus exactly the rest of i's neighborhood, since |Uij|≥5. Adjacent lows have identical closed neighborhoods. Any high point has degree ≥10, even if all its edges are simple.
* For a in Uij, its degree is ≥4f(ija)+2 via Uai. The degree is also ≤6d(a), and less than D. This gives f≤3 and d(a)≥f(ija). Hence 5e(ij)≤D−d(i)−d(j), which rules out e≥3 as then both endpoints would be high. Thus e(ij)≤d(j) always, so 6d(i)≤D−d(i), proving d≤2.
* If all of S is low, it splits into cliques of 7, so 7 divides D. Otherwise |S|≥11 and some low exists. Every high i is adjacent to every low a. Else i and its neighborhood account for ≥2+10 units of D, and the closed neighborhood of a for 7 more: any overlap is at high vertices (low neighbors of a have the same closed neighborhood).
* For two high i,j, every low a belongs to Uij, as j belongs to Uai. If e(ij)≤1 then |Uij|≤5. Fix such a low a. There are at least four uncovered fourth points for ija; these exhaust Uij minus a and are all neighbors of a. But now the closed neighborhood of a contains all lows and highs, impossible. Thus every high-high pair has e=2. At any high i we have e(ij)=d(j) for every other j. Hence D=2+6·2=14 is divisible by 7 again.

But nm mod 7 is nonzero and ≤3. Hence D>17 rules out the top three Johnson sizes. `solution.lean` checks this argument from `CWBounds`.

For A(48,8,8), apply Johnson to this bound: count all point-block incidences, deleting the fixed point in each row to get an instance at (47,8,7). Thus at most ⌊48·5093/8⌋ = 30558 blocks.
