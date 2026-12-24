# A(59,14,8) = 57

`solution.lean` proves the upper bound using the modules under
`../../bounds/lean` listed in `check`. Run `./check` in this directory to
compile them and print the axioms (only propext, Classical.choice and
Quot.sound). The proof is self-contained relative to Mathlib and CWBounds.
The live table already gives 57 (use a plane of order 7 on 57 points).

## Reducing 58 words to a small matrix

A position occurs at most 8 times: all its companion positions are distinct.
Let A be the point-by-word incidence matrix. A point i occurring 8−dᵢ times
misses (is never paired with) 2+7dᵢ other points. The deficits d sum to 8;
call the m points with positive deficit low, the others high. Write G for the
adjacency matrix of missed pairs, J for an all-ones matrix. Then

    M = AAᵀ − J + ddᵀ/6 = 7I − diag(d) − G + ddᵀ/6
      = (A − d1ᵀ/6)(I − J/64)(A − d1ᵀ/6)ᵀ.

This correction to the Gram matrix eliminates the dense interactions of high
points while retaining singularity. And the middle factor has determinant
6/64: every principal minor of size 58 multiplied by 6 must be a rational
square (`Square58`, `Transfer58`). Both conditions matter.

### m at most 5

In the induced high graph, G is a matching plus isolates. Indeed each high
point x occurs in at least 8−m pure (all-high) words. Each pure word has
one disjoint mate since it meets 8·7 others. If x missed two highs, each
mate would contain both (a high point not on a pure word meets each of its
points unless one of its 8 words is the mate). Thus the same mate would be
disjoint from at least three words on x, impossible. Counting pure words and
isolates similarly bounds the number X of isolated highs:
`(10−m)X ≤ 8m−8` (`Matching58`).

Eliminate highs by Schur complement. Each matched pair has determinant 48
and inverse with diagonal 7/48 and off-diagonal 1/48; an isolate contributes
7 and inverse 1/7. For distinct low i,j, write gᵢⱼ for Gᵢⱼ, aᵢⱼ for the
number of isolates missing i,j and bᵢⱼ for the number of matched pairs whose
endpoints miss i,j respectively; take all three diagonals zero. Thus
X = ∑a/2, ∑(2g+a) = 6m−6 by counting missed pairs, and each row sum of
g+a+b equals 2+7dᵢ less a nonnegative even number (matches missing the
same low twice). The remaining matrix S satisfies

    6Sᵢᵢ = 40 − 13dᵢ + dᵢ² + ∑ⱼ(gᵢⱼ + aᵢⱼ/7 + bᵢⱼ/8)
    6Sᵢⱼ = dᵢdⱼ − 6gᵢⱼ − 6aᵢⱼ/7 − bᵢⱼ/8   (i≠j).

It must be singular and every principal cofactor times
`6 · 48^((59−m−X)/2) · 7^X` a square (`Plan58`, `Profiles58`, `Schur58`,
`Valid58`). We sort d. With m=1 the square condition fails immediately.
`Small58` and the `Four*` modules check m=2,3,4 by exact finite enumeration
using the Lean kernel. For speed: the determinant is affine in the final b,
and b only adds a positive semidefinite Laplacian. In dimension four we
first eliminate the all-ones direction and use positive definiteness to
skip many cases without scanning b. Even among singular survivors one can
rule out the square condition by reduction modulo 101.

For m=5 we instead distribute the diagonal 40−13dᵢ+dᵢ² among the pairs.
`Energy58` gives the certificate: if each pair's quadratic form is
nonnegative and there's diagonal to spare, kernel vectors must vanish on
all points with a surplus. For deficits 11222 and 11123, `Light58` uses
weighted diagonal dominance, charging for an edge with p=dᵢdⱼ at i
`max(p,5−p)·rⱼ/rᵢ + 5aᵢⱼ/7` (omit the a term at p=6), using X≤6.
For 11114 charge a 1–4 pair 16 at the 1 and 1 at the 4. On 1–1 use the
same formula as before but replace the maximum by 1 if covered, 4 if not,
weight each 1 by 100 + 5 times its a-degree among the ones minus 14 times
its covered degree there. `Heavy58`, `Five58` prove these budgets suffice
with strict surplus except when all 1–1 pairs are missed. Then equality
forces no a, no missed edges to the 4 and no b to it either. `Ex58` checks
the square obstruction in this exceptional case.

### m from 6 to 8

Normalize a kernel vector to attain maximum absolute value +1, necessarily
at a low point; high values are ≤2/7. `Cost58`, `Rent58`, `Large58` bound
the contribution of highs to the quadratic form and charge pairs of lows
with a strict surplus to exclude m=6,7. For m=8 all deficits equal 1 on the
lows. Their values must sum to at least 54/7 (`Max58`). Summing the eight
low equations bounds how many low pairs can be covered: two or more
contradict the high bound (`More58`). With one covered pair there are at
most three isolated highs by counting pure words, and any nonisolated high
has value ≤1/6 by combining its equation with that of a high neighbor. This
improvement suffices (`Iso58`, `One58`). Finally if **no** low pair is
covered, adjoin the low set as a 59th word. This reduces the last case to
the following independent argument (`Regular59`).

## Two unions of cycles

Suppose we have 59 words. Any position occurs in at most 8 words since their
other positions are disjoint; equality must hold everywhere. Thus the square
incidence matrix B is regular on both sides. Any two rows share at most one
column, and dually. Each row misses just two other rows since it meets 8·7.
Join the pairs that miss, forming a union of cycles with adjacency matrix A;
let A' be the dual on columns. We have

    BBᵀ = 7I + J − A,   BᵀB = 7I + J − A',   AB = BA'.

I tried reasoning with the determinant of this Gram matrix but the square
condition alone doesn't exclude even a single long cycle. Instead, use the
third identity to restrict the cycles themselves.

Along any two oriented cycles write the incidences as b(i,j). Then

    b(i−n,j) + b(i+n,j) = b(i,j−n) + b(i,j+n)

holds for n=1 and hence every n, by telescoping diagonal differences. Thus
shifting a column by the length of an incident row's cycle preserves that
incidence, and conversely. Incident lengths are comparable by divisibility:
otherwise the two moves produce a forbidden 2-by-2 rectangle of ones.

* No cycle has length 4 or 8. Indeed opposite rows of a cycle of length
  2k≥4 share a column. Moving that column by 2k must fix it by uniqueness.
  So the identity with n=k equates simultaneous halfway translates; moving
  by k must also fix the column. Its length therefore divides k. This first
  excludes 4 on either side, then 8.
* If a prime p divides a row length and all incident column lengths, at most
  eight rows have lengths not divisible by p. These exceptional rows all
  meet the original row, and no two can use the same column: moving the
  column by the product of their lengths preserves both incidences without
  fixing the column. Thus their total number r is ≤8 and r≡59 mod p.
* A row length 5 meets only columns of length divisible by 5, by
  comparability. Then r=4, impossible as whole cycles without length 4.
  For p=3 the possibilities r=5 or 8 cannot be made out of cycles either
  (3 and 6 are not exceptional; 4,5,8 are excluded).
* If the shortest cycle on either side has length s<59, choose a prime
  divisor p of s. The exceptional-row argument applies by minimality, and
  r>0 since 59 is prime. Thus s≤8. Only 7 remains, giving r=3<s. So each
  side is a single 59-cycle.

## A congruence on the cycle

The 7 in the Gram identity suggests the recurrence
`s(i+2) = 7s(i+1) − s(i)` starting `a,b`. I looked for prime factors of the
cycle recurrence where 45, its discriminant, is nonsquare. At 353 the
sequence repeats mod 353 after 59 steps. Restrict the integer sequence to
indices 0 through 58, giving a vector g. Then `(7I−A)g` is supported at
0 and 58, with values `353 D0, 353 D1`. The proof computes these two linear
forms exactly. In particular 353 divides the sum of g (sum the defect), and

    gᵀ(7I−A)g / 353 ≡ 69(a²−7ab+b²)  (mod 353).

This vanishes only for a=b=0 mod 353: 45^176 is not 1 mod 353.

Now any vector in the mod-353 kernel of Bᵀ has sum zero by regularity. By
the Gram identity it obeys the recurrence, so lifts to such a g. The sum of
squares of Bᵀg is divisible by 353², and so is the square of the sum of g.
Subtracting shows that the displayed congruence vanishes. Thus Bᵀ has
trivial kernel mod 353, and so by duality does B. Yet taking a=1,b=0 in
the recurrence gives a nonzero vector killed by BBᵀ mod 353. Contradiction.
