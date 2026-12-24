Suppose 59 words. Use ordered pairs throughout, and write o for overlap. Join disjoint words by edges. The main step beyond ordinary LP bounds is to prove that every edge has endpoint degrees summing to at most 8.

* Fix Z and choose k neighbors A. On the 20 coordinates outside Z let s count incidences with A. Then ∑s=9k and ∑s²≤9k+3k(k−1) since distinct overlaps are at most 3. As ∑(s−2)(s−3)≥0, k=6 is impossible. If k=5, everything is tight: s is 2 or 3 everywhere, any two of A meet in 3, and s sums to 21 on each Y in A.
* In that case Y cannot have three neighbors B besides Z. Indeed, they are all outside A. On the 11 positions V outside both Z and Y let b count incidences with B. Here ∑s=24 and ∑b≥18. Also ∑b(b−1)≤18 (six overlaps), ∑sb≤36 (4×3 overlaps). Now ∑(b−2(3−s))²≤0 by expansion. So b is even throughout V and ∑sb=36. But then on each of the four words of A besides Y, b must sum to 9 on V. Impossible.
* Thus degrees d are at most 5 and all neighbors of a degree-5 word have degree at most 3. Summing d₁+d₂−8 over edges gives ∑d(d−4)≤0, hence ∑d≤236.

The remaining ingredients are elementary second moments. With P(o)=o(o−1), counting p, the words containing an ordered pair of distinct coordinates, gives ∑P=∑p²≥11∑p−30·29·28=22368 by integrality. Also ∑Q≥0 for Q(o)=189P(o)−896o+1296: for word X with bits x, take an array with zero diagonal and entries 189 xᵢxⱼ−56(xᵢ+xⱼ)+18 elsewhere. It has zero row sums and its inner product with the array for Y is 189 Q(o). Square the sum of arrays.

For o=0,1,2,3,9, check 3Q+329P≤1200+2688[o=0]+43008[o=9]. Summing gives 329·22368≤1200·59²+2688·236+43008·59, false.

The approach came from looking at which small shell sizes around fixed words have tight Plotkin inequalities. At size five, saturation propagates across an edge, unlike a simple shell cap in the three-point SDP.
