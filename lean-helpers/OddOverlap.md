# Odd overlap: a finite arithmetic bound for all odd weights ≥7

[OddOverlap.lean](OddOverlap.lean) proves the theorem below once
(`Singletons.extended` and `Singletons.shifted`, with `nextX` for iteration; also `odd_overlap` and `nextStage` for the simpler tests), then applies
it eight times. Compile against `CWBounds.lean` with Mathlib. Each
application and the theorem use only `propext`, `Classical.choice` and
`Quot.sound`. The standalone proofs in `limits/` specialize this proof or an earlier version.

## Results against the starting table

Here `d=10,w=7`. `L` is the excluded size; the last pair in `stages`
is the final `(L,T)` of the theorem. The remaining columns are the link
size cap `M` and the majorant parameters. Each row is a direct improvement;
the last column lists **additional** improvements by repeated Johnson1
(in order, incrementing both n and w).

|n|old → new|stages|M|d′,e|Johnson1 descendants, new upper|
|--:|:--|:--|--:|:--|:--|
|25|32 → 31|(32,9)|9|8,72|100|
|27|48 → 43|(44,73)|13|full, u=3|150, 483, 1449, 4083|
|28|56 → 53|(54,113)|14|4,58|192, 640, 1984|
|29|66 → 62|(35,28), (63,162)|16|7,112|232, 799, 2556|
|30|85 → 74|see application30, ending (75,261)|20|mixed shift, cut=17|286, 1016|
|31|109 → 92|see application31, ending (93,409)|25|mixed shift, cut=21|368|
|32|124 → 112|see application32, ending (113,675)|31|mixed shift, cut=26|462|
|33|146 → 140|see application33, ending (141,1075)|38|mixed shift, cut=31|595|

At n=26 this test alone misses: for L=36 both sides allow 48 ordered
odd intersections. [A separate rigidity argument](../../limits/26-10-7/how.md)
excludes equality (and deals with the other exceptional rank), giving 35.
It is **not** counted among the eight or the sixteen descendants above.
No other odd weight ≥7 at d=2w−4 occurs in `records.tsv`. We know of no
publication of this particular combination of private residuals, Parseval
and link bounds; the ingredients include standard rank, Turán, integer
moment and Fourier inequalities.

## Statement

Take **any** natural length n and odd w=7+2p, distance 2w−4. Take L≥1.
All sizes, coefficients and parameters below are nonnegative integers
except where a difference is explicitly allowed to be negative. Write
`x₊ = max(0,x)`. Start with `f(x)=0`. A stage `(L,T)` passes if for each
`1 ≤ r ≤ n`, with

    W = (L−r)₊,    k = floor(W/r),    G = max(f(W), 2kW−k(k+1)r),
    a = 2^floor((n−r)/2),    P = a²−1,    S = floor((4W+4+G−T)₊/2),

at least one of the following holds (`testE`):

1. `T ≤ 2W+G`;
2. `T+2P ≤ 4W+G`;
3. `r=n` and `T ≤ 6W+G`;
4. `T+4P+2·2^(n−r) ≤ 6W`;
5. `a+4 ≤ 2S` and `2T+(a+4)S ≤ 8W+5+S²+4(S−r−1)₊`.

The extended version adds tests 6 through 9 below. After a passing stage set `f(x)=T` (or round T up to even with `nextX`) for all `x≥L`, leaving it unchanged
elsewhere. Stages may be repeated with different L and T. Use the last
passing `(L,T)` and put `U=2 ceil(T/2)`. For each m write

    q = floor((w−1)m/(n−1)),
    s(m) = m²+(w−2)m + (n−1)q(q+1) − (2q+1)(w−1)m.

Here and below s may be negative. Take truncated subtraction for `n−1`
and quotient 0 for division by 0 (Lean conventions). Require `s(M+1)<0`
for some M. **Then A(n,2w−4,w) ≤ L−1** if one of the following holds:

* **Plain majorant.** Some d′,e satisfy `s(m)₊ + d′m ≤ e` for all
  `0≤m≤M` and `ne < U+d′wL`.
* **Full links.** Some u satisfies `2u(w−1)M = M²+(w−2)M+(n−1)u²`.
  For every h=0,…,n there are t≤h and z,d′,e,c with `d′M ≤ e+c` and
  `ne+ch < zU+d′wL` such that for every `0≤m<M`,

      b = (w−1)m−tu,    N = (n−1−t)₊,    q = floor(b₊/N),
      z [m²+(w−2)m−tu² + Nq(q+1) − (2q+1)b] + d′m ≤ e.

  Here b may be negative. See `application27` for
  small piecewise choices of the witnesses in this test.

* **Shifted columns.** Choose a cut and put t(m)=1 if m<cut, 0 otherwise.
  For each h=0,…,n choose a,z,d′,lo,hi with
  `h·lo+(n−h)·hi < (a+z)U+d′wL`. For each m=0,…,M require, with t=t(m),
  `b=(w−1)m`, `y=b+(h−t)₊` and `q=floor(y/(n−1))`,

      a[m²+(w−2)m+2tb+(n−1)t²+(n−1)q(q+1)−(2q+1)y] + z·s(m) + d′m
        ≤ t·lo+(1−t)·hi.

  Here lo,hi may be negative; `rates30` through `rates33` encode
  `(d′,lo+8192,hi+8192,a,z)` to allow arithmetic in naturals.

## Why this works

Make the graph of odd intersections. Distinct words meet in at most two
positions, so odd means singleton, and the ordered edge count E is the
sum of ordered edge counts over point links. Each stage certifies `E≥T`
for codes of size ≥L, hence `E≥U` by parity. To see this, take a maximum
independent set R. Its r vectors are orthonormal over GF(2), so `r≤n`.
The outsiders have size ≥W and ordered edge count J≥G: use the previous
stage guarantee and the balanced-clique Turán bound since their
independence number is ≤r. Every outsider has a neighbour in R. If r=n
it has at least three: expansion in the orthonormal basis has odd weight
and cannot be a single basis vector. This gives tests 1 and 3.

For each outsider subtract (XOR) its neighbours in R to get its residual
orthogonal to R. For the private outsiders (one neighbour), the residuals
are even, nonzero and distinct: a dependency of four distinct words would
cover one by the other three, impossible since w>6. Adjoin zero to form D
of size s. The even part of the orthogonal complement has size ≤a²
(if n−r odd the all-ones vector plus the sum of R is odd in the complement).
Hence `s−1≤P`. Also `E≥J+4W−2(s−1)`, giving test 2.

For double outsiders (two neighbours), the odd residuals are distinct
on an independent subset: if two neighbourhoods overlap, cancellation
leaves at most four words; if disjoint, equal odd residuals force an edge.
Thus the doubles have independence number ≤2^(n−r). For y doubles, Turán
gives `J≥2y−2·2^(n−r)`; combine with `E≥J+6W−4(s−1)−2y` for test 4.

Finally let `F(v)=∑_{x∈D} (−1)^(v·x)`. Parseval gives `∑ F(v)²=2^n s`.
Every v in D represents at least `2^n/a²` copies of its value, in disjoint
classes: translate by sums of R and, for n−r odd, optionally by all ones.
Thus `∑_{v∈D} F(v)²≤a²s`, so `∑_{v∈D} F(v)≤as`. The latter sum is s²
minus twice the ordered nonorthogonal pairs. Those pairs give edges
between private outsiders with different neighbours. Private outsiders
with the *same* neighbour form a clique (else enlarge R), but their
residuals are orthogonal; such cliques give ≥`2(s−1−r)₊` extra edges.
Hence `2J ≥ s²−as+4(s−1−r)₊`. If `E<T`, then `s≥S` by the private count.
In test 5 the quadratic `s²−(a+4)s` is nondecreasing there. Substitution
in `2E≥2J+8W−4(s−1)` gives `2E≥2T−1`, a contradiction.

For the opposing upper estimate, in any m members of one link, column
counts x outside the common point sum to `(w−1)m`; their squares sum to
`m²+(w−2)m` minus the ordered edges. Sum `(x−q)(x−q−1)≥0` to bound
these edges by s(m). This forbids even a subset of M+1, and summing the
plain majorant contradicts `E≥U`. In the second test, a full link (size M)
has zero edges and every other column count exactly u, by summing
`(x−u)²`. If h links are full, fix t of them; at every nonfull link the
counts on those positions must be u by symmetry. Remove them before
applying the same integer inequality, giving the displayed adjusted bound.
Sum over all links to contradict `zE+d′wL ≥ zU+d′wL`.

For shifted columns, let mᵢ be link sizes and tᵢ=t(mᵢ), h=∑tᵢ. At link i,
replace each count xᵢⱼ by xᵢⱼ+tⱼ (j≠i), so the total is y. By symmetry
xᵢⱼ=xⱼᵢ, summing squares over all links now adds exactly
`∑ᵢ (2tᵢ(w−1)mᵢ+(n−1)tᵢ²)`. Bound the shifted sum of squares below
by summing `(xᵢⱼ+tⱼ−q)(xᵢⱼ+tⱼ−q−1)≥0`. Use this inequality a times and the plain
inequality z times before summing. Then the test forces
`(a+z)E+d′wL ≤ h·lo+(n−h)·hi`, a contradiction. The shift detects costs
hidden by optimizing each row separately: an underrepresented column
can make a row nonuniform even when the row average is high.

## Four extra tests for the extended version

Write `J₁,J₂` for the ordered edge counts within the private vertices
and within the doubles respectively. Recall `J≥G`, `J≥J₁+J₂` and that
`E<T` implies `s≥S` and `J≤T−1−4W+2(s−1)`.

**6. Doubles (`tD`).** Choose integers k≥1 and h≥0. Set
`c=floor(2^(n−r)/2)` and `t=a+8k`. Require that h minimizes
`x²−tx` on `[S,P+1]` or gives a lower value: use `2h=t`,
`h≤S` with `2h≥t`, or `h≥P+1` with `2h≤t`. Test

    2k(T+(k+1)c) + ht + 2G < 2k(6W+1) + 2kG + 8k + h².

Indeed the doubles' independent sets have size at most c: the distinct
residuals described above are **odd**, so occupy at most half the
complement. Thus `J₂≥2ky−k(k+1)c`. Combine `2J₁≥s²−as` with this and
`(k−1)J≥(k−1)G`, then substitute in `E≥J+6W−4(s−1)−2y`. Minimizing
the resulting quadratic shows that this test implies `E>T−1`.

**7. Weighted private cliques (`tW`).** Each centre and its b private
vertices form a clique. Use **all** ordered distinct pairs in this
clique, taking the XOR of each pair and giving it weight `v_b≥0` where
`b v_b≤K`. The XORs are even and orthogonal to R. The only repetition
is switching order (no four-word dependency). Put

    A = ∑ b(b+1)v_b,   B = ∑ b(b+1)v_b²

summing over centres. The weighted Fourier argument gives

    A² ≤ 2aB + 8K²[J₁ − ∑ b(b−1)].

In detail, the total squared transform on the cube is `2^n·2B` by
Parseval, since both orientations coincide. Restrict to the XORs
(with both orientations counted) and divide out translates as before:
the sum of squares is at most `4a²B`. Cauchy gives at most `2aB` for
the weighted sum of transform values there. This sum is A² minus twice
the weighted count of nonorthogonal XORs. Such pairs require an odd
intersection between some endpoints from different cliques: within a
clique all endpoint dot products are 1, so XORs are orthogonal. Only
private-to-private edges can contribute, and each endpoint occurs with
total weight `2b v_b≤2K`. This proves the inequality.

**7a. Restricted Parseval (weight 7).** In test 7 only, we can use
`a/2` in place of `a` when `n>r` and `n+r ≡ 2,4,6 mod 8`.
Here `a=2^((n−r)/2)`. Indeed all the clique XORs xᵢ have weight 12,
so q(xᵢ)=1, with q and the orthogonal complement D of R as in test 9.
Let `F(v)=∑ᵢ wᵢ(−1)^(xᵢ·v)` with wᵢ the corresponding clique weights,
and `H=∑ᵢ wᵢ F(xᵢ)`. Put `G=∑_{v∈D} q(v)`; then `G=−a` or `±ia`.
Cauchy and Parseval give

    H² ≤ 2B∑_{v∈D, q(v)=1} F(v)²,     ∑_{v∈D} F(v)² ≤ 2a²B.

Moreover `∑_{v∈D} q(v) F(v)² = G H`. To see this, expand F² and
translate each summand by xᵢ+xⱼ; q(xᵢ+xⱼ) is precisely the sign
`(−1)^(xᵢ·xⱼ)`. When `G=−a`, bound `2[q=1] ≤ 1 + Re q` to get
`H² ≤ B(2a²B−aH)`, hence `H ≤ aB` as required.

For imaginary G use `4[q=1] = 1 + 2 Re q + Re(q²)`. Here the sum of
q²F² on D vanishes. Indeed each term after expansion involves the sum
of a character `q(v)² (−1)^((xᵢ+xⱼ)·v)` over D. Only a trivial
character could give a nonzero contribution. But then at v=xᵢ we see
that xᵢ and xⱼ are orthogonal; translating v by xᵢ+xⱼ conjugates q(v),
contradicting nonreal G. Thus `H² ≤ a²B²`, completing the argument.

Set `K=960, H=8K², m=(S−1)₊`. Choose natural q,d,e,l with `(2+2l)H≤d≤48H` (l uses the h field of the certificate).
For `b<49` put `v_b=min(floor(K/b),floor(q/(2a)))` (zero at b=0),
and put `v_b=0` otherwise. Test

    db−e ≤ b(b+1)(2q v_b − 2a v_b²) + H b(b−1)    (b=0,…,48),
    H(T−1) + er + q² < H(4W−2m+2l(W−m)−l(l+1)r) + dm.

The first inequality holds automatically for larger b. Summing and
using `A²≥2qA−q²` gives `d(s−1)≤HJ₁+er+q²`. Combine with
`E≥4W−2(s−1)+J₁+2l(W−s+1)−l(l+1)r` and `s−1≥m` under the assumption `E<T` to get a
contradiction to the second test. Here we used Turán on the graph of nonprivate outsiders, whose independence number is also at most r.

**8. Deletion (`tDel`).** Put m=(S−1)₊ as before. Test

    3+a ≤ m,    T+3a ≤ 4W + f((W−3)₊) + m + 3.

If E<T, there are p=s−1≥m private outsiders. Remove three of these,
one at a time, retaining R (still maximum). At each step the current
number b of private vertices is at least p−2, and `2J₁ ≥ (b+1)(b+1−a)`
by test 5's argument. Hence some private vertex has twice its degree
in the private graph ≥ b+2−a ≥ p−a, using integrality and b≥a. By
removing such vertices we obtain `J ≥ f((W−3)₊) + 3(p−a)+3` (savings ≥ p−a+2, p−a+1, p−a). Combine with
`E ≥ J+4W−2p` and p≥m to contradict E<T. The Lean lemma `drop_bound`
supports any number of deletions with savings decreasing by one at each step.

**9. Gauss sum (`tGauss`, weight 7).** Test

    T + 4P ≤ 6W + G,   2^n + 2 Re[(1+i)^(n+r)] < 2^r · 4S.

If there are no doubles then E≥6W+G−4P. Otherwise the orthogonal
complement A of R in the binary cube contains an odd vector (a double
residual), so precisely half its members are even. For a binary vector
v write q(v)=i^wt(v). Then

    ∑_{v∈A} q(v) = (1+i)^(n+r) / 2^r.

Indeed, start from the sum `(1+i)^n` over all vectors. Impose orthogonality
to each successive row x∈R in turn. The new sum multiplied by (1−i)
gives the old sum: translation by x maps the new kernel onto the discarded
coset and multiplies q by q(x)=−i since q(v+x)=q(v)q(x)(−1)^(v·x).
This proves the formula. The number of elements of A with q(v)=1 is
therefore `2^(n−r)/4` plus half the real part of that sum, and is at
least s since the private residuals have weight 12 and are distinct and
nonzero. The second test then rules out s≥S.

Two refinements for weight 7 (`application33`):

* Even without assuming the existence of doubles, the number of vectors
  in A with q=1 is at most half of `2^(n−r) + Re[(1+i)^(n+r)]/2^r`
  (bound the number of even vectors by all of A). Thus in test 9's first
  condition we may replace P by this quantity minus one.
* Double residuals are XORs of three words, with two intersections
  of size one and one of even size. Thus their weights are 1 modulo
  4, so q=i. When there is a double the number of elements of A with
  q=i is `2^(n−r)/4 + Im[(1+i)^(n+r)]/2^(r+1)`. Distinctness on
  independent sets gives permission in test 6 to replace c by the
  minimum of c and the nonnegative part of the floor of this expression.
