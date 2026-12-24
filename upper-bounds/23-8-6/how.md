# A(23,8,6) = 77

A pair is full if it lies in five words, the most possible since no triple repeats. Such a pair has exactly one uncovered completion to a triple.

Suppose xyz is uncovered, with xy and xz full. In the link at x, the five words on y and the five on z partition the other 20 points into rows and columns of size four. No cell contains two points, by triple uniqueness. Relabel so the missing cells are the diagonal. Each further word at x gives a derangement of five letters: its five points use distinct rows and columns. Two such derangements can agree in at most one place. The graph of compatibility on 44 derangements has no 9-clique. The Lean proof verifies the bit matrix and rules out a clique by a kernel-checked include/exclude recursion, so the degree of x is at most 18. When there are at least six derangements, at most four cells appear three times, also checked in Lean. Thus for degree at least 16 at most six pairs through x are full (each point outside xyz on such a pair uses its cell three times).

Thus every point has degree v ≤ 21: degree 22 would force all pairs full. Assume at least 79 words. Call a point saturated if v = 21; write S for their number, T = 23−S, a = max(0,20−v) and A = ∑a. Thus T + A ≤ 9. At each point x let d(x,y) be 5 minus the degree of pair xy (zero on diagonal). Call y low if d>0, high if distinct with d=0. Write k and f for the numbers of low and high neighbors respectively. We have ∑d = B = 5(22−v); f ≤ v.

Let U(x,y,z) be the indicator of an uncovered triple of distinct points. For each y different from x, ∑z U(x,y,z) = 1+4d(x,y); let h(x,y) count just the summands with z high at x. Let I(x,y) count summands with z high at both x and y, J(y)=∑x I(x,y), and i(z) be the total contribution via z, so ∑J=∑i. Then i ≤ f by uniqueness. If i>0, the grid argument applies, so v≤18 and if v≥16 also f≤6. Thus i≤3a.

### Saturated links

At a saturated x the incidence matrix of the 22 remaining points against the 21 words through x has a nonzero left kernel vector u. Multiplying by the transpose shows

    (4−d(x,y)) u(y) − ∑z U(x,y,z) u(z) + total(u) = 0.

Each high neighbor misses exactly one low neighbor (as i(x)=0). Thus ∑low h = 22−k and the matrix G of U(x,−,−) restricted to low neighbors has entry sum 2k−2. The equations at high neighbors yield (26−k)total(u)=∑low (4+h)u, so u restricted to low neighbors is nonzero. Substitution in the remaining equations shows that

    (diag(16−4d−h)−4G)(26−k)+(4+h)(4+h)ᵀ

is singular. Enumerate d summing to 5 and symmetric zero-diagonal binary G of the given sum, with h=1+4d−rowSum(G). A kernel-checked pivot test (integer elimination without division) for k=3,4,5 leaves only cases satisfying these conditions, also immediate for k≤2:

- k≤4;
- h≥4d−1 at each low neighbor;
- if d≥2 then h≥8, or even h≥9 when k=4.

### Charging

For saturated x,y we have I(x,y)≥d(x,y) by inclusion-exclusion on h(x,y) and h(y,x). Thus 5S ≤ ∑nonsat B + ∑I ≤ 10T+8A, so A≤2.

Every saturated x sends weight to each neighbor y with d≥2: 1 if h(x,y)=8, otherwise 2. Each sends at least 2: otherwise d≤2 everywhere and k≤3, impossible with ∑d=5 and at most one d=2.

We claim y receives at most 2J−2i plus (if nonsaturated) 1+11a. For saturated y this is immediate. Otherwise the number of senders is at most min(k,B−k). If a=2, this gives at most ten senders, and if i>0 then k≥16 so at most four senders and i≤6. If a≤1 then i=0. For each sender x we have h(x,y) ≤ k(y)−1+I(x,y) by counting low neighbors of y other than x. Thus if k≤8 every weight is covered by 2I(x,y). If k≥9 and a=1 there are at most six senders. If a=0 and k≥9 there can be only one sender and only at k=9, when its weight is ≤1+2I(x,y).

Summing gives 2S≤T+11A. But S≥14+A, T≤9−A and A≤2, impossible.

### Ruling out 78: links with four low neighbors

Now take exactly 78 words. We have S = 8 + A, T = 15 − A. First dispose of a saturated point x with k=4. Its low neighbors have deficits 1,1,1,2. The singularity test here forces the uncovered pairs among those four in the link to be exactly a triangle on the three ones. The link is unique up to relabeling (`model4`), as follows:

- A line is a word through x minus x. It is disjoint from as many other lines as the sum of deficits on it. For disjoint lines each high point on one must miss a low point on the other.
- The three lines through the deficit-two point use one deficit-one point each. The remaining nine lines on the ones are disjoint from one line each, necessarily through the two: four high points cannot all miss the same one, since only three do. Thus each line through the two has all its three high points missing a common one. This gives a derangement of three points, unique up to relabeling.
- Nine highs miss the two. They are partitioned into triples by the lines at each one not through the two. This gives a Latin square of order three. Normalize the square; the nine remaining lines are determined by meeting the earlier lines in at most one point and by being disjoint from none of them.

Renumber x as 22 and the two as 0. The other 57 words (not on x) are among the 546 arcs: six-subsets of 0 through 21 meeting each line at most twice. At least one of them contains 0: otherwise 0 has degree 3, impossible by the total deficit 15 from 21 per point. Take a code and such an arc of maximal bit mask. Six explicit automorphisms of the link suffice to show that only eight masks remain possible. For each, use a separate LP on the other 56 words. Point, pair and triple degrees are at most 21, 5 and 1, reduced by the contributions of the 21 fixed words and the selected arc. The LP dual assigns nonnegative weights to these constraints so that every arc has score at least a scale D but the total weighted capacity is strictly less than 56D. These integer certificates were found using SciPy linprog and scaling; all checks of the certificates, enumeration and symmetry reduction are in Lean.

### Charging at 78 when all saturated links have k≤3

Here S=8+A. Each saturated x sends R(x,y)=max(0,min(3,d(x,y))−1) to each y, thus at least 2 in total by ∑d=5 and k≤3. Let r(y)=∑x R(x,y), j(y)=∑saturated x I(x,y). We claim for nonsaturated y and a≤8:

    3r + 2i ≤ 12a + 4j.

Indeed r≤10+5a−k. On lines of the y-link let l count high points. Then ∑l=5f and ∑l(l−1)=f(f−1)−i. The inequalities obtained by summing (l−1)(l−2)≥0, (l−2)(l−3)≥0 and (l−3)(l−4)≥0, together with i≤f≤v and the grid bound (i>0 with v≥16 implies f≤6), suffice when a≥5 or i>0. They also give i≤2 whenever a≥7.

Suppose then i=0 and a≤4; we need only handle k<10+a. Write s(x) for the number of lines through a low x on which it is the only low. Counting low points and pairs of low points per line gives 2∑s≤k²−23k+142−6a−i (Singleton23). Thus k≤11. A line with just one low has four highs; each of the other v−1 lines can meet it at most once, so d(x,y)>a if s(x)>0. For saturated x sending positive weight,

    4d ≤ h(x,y) ≤ k−1+I(x,y),
    6+h(x,y) ≤ d+k+I(x,y)+s(x).

For the second inequality, among k−1 other lows at y at least 5−d−s(x) are covered with x. Thus R(x,y)≤I(x,y) if d≥3 or k≤8, or if a≥2 and d=2. If a=1 and k=9 or 10, we have 2R≤2I+s(x), and ∑s≤8 suffices. The remaining exception (a=0,k=9,d=2,I=0) is impossible:

For a saturated sender x with d(x,y)=2, h(x,y)≥8, I(x,y)=0, k(y)=9, deg(y)=20: x has three lines in the y link. The eight other lows at y all miss x (on the underlying triple), so the three lines consist of x and three disjoint groups of four highs. Since i(y)=0 every pair across groups is covered. Thus the 16 further lines meeting a given group meet all three. The remaining line W has five outsiders, including the last high (it hits each group in four pairs, but has degree five). Each of 16 lines meets W, by summing the degrees on W. Thus they meet a fourth group of four in one point, forming an orthogonal array. Disjointness in these four coordinates, extended by equality, is an equivalence: if R and T are disjoint, any line through a point of R except R itself meets T by pairing that point with T's points in the other three groups. Each class has four lines. But W partitions them into sets of size at least three, each in one class. This is impossible as five sets cannot fit into four classes.

Let E,F,M be the sums over ordered saturated pairs of d,R,I respectively. Since 2∑j ≤ ∑i+M by symmetry, summing the claim gives 6S+2M ≤ 12A+3F (Agg23). This inequality holds even if some point has a≥9: then M≤∑i≤2+3(A−9) by i≤3a at all other points.

Finally let N count ordered uncovered triples of saturated points, and Z count those with all three pairs low. Inclusion-exclusion counting uncovered triples with no saturated point gives

    N+129S ≤ 1266+3S²+12E.

Each saturated low pair has 1+4d uncovered completions, hence at least max(0,S−18)d saturated completions (S≤22 here since S=23 would imply A=0). Thus 3 max(0,S−18)E ≤ 2N+Z by counting low pairs in triples. Also, for a saturated low pair xy, the count of completions low at both ends plus h(x,y)+h(y,x) is 1+4d+I(x,y). Using h≥4d for d≥2 and h≥3 for d=1 gives Z+E+4F≤M. These three inequalities (Z23), together with 6S+2M ≤ 12(S−8)+3F, contradict each other for every S=8,...,23 (Close23).

### Build

With Mathlib and Lean as for CWBounds, compile the modules in `bounds/lean` in this order (`lean -j1 -o X.olean X.lean` with the directory in LEAN_PATH):

- CWBounds Check23 Grid23 Link23 Gauss23 Bound23 Strong23
- Model23 Base4 Extract4 Dis4 Frame4 Proto4 Parts4 OA4 Last4 Assemble4 Canon4
- ArcMask23 ArcCheck23 ArcLP23 Arc4 Cap4 Seed4 Relabel4 Sym4 Dual4_0 Dual4_1 NoSeed4
- Pay23 Singleton23 OA23 High23 Agg23 TTT23 Extra23 Z23 Close23

Then check solution.lean with that same path. The checks use `decide +kernel`, not native evaluation. The lower bound 77 is from the table.
