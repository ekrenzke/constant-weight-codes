import Base58
open Finset
namespace P58
structure Plan (m : ℕ) where
  d : Fin m → ℕ
  g : Fin m → Fin m → ℕ
  a : Fin m → Fin m → ℕ
  b : Fin m → Fin m → ℕ
  pos : ∀ i, 0 < d i
  sorted : Monotone d
  tot : ∑ i, d i = 8
  gg : ∀ i j, g i j ≤ 1
  gs : ∀ i j, g i j = g j i
  asy : ∀ i j, a i j = a j i
  bs : ∀ i j, b i j = b j i
  gd : ∀ i, g i i = 0
  ad : ∀ i, a i i = 0
  bd : ∀ i, b i i = 0
  bound : (10 - m) * (∑ i, ∑ j, a i j) ≤ 2 * (8 * m - 8)
  count : (∑ i, ∑ j, (2 * g i j + a i j)) + 6 = 6 * m
  rem : ∀ i, ∃ k : ℕ, (∑ j, (g i j + a i j + b i j)) + 2 * k = 2 + 7 * d i
namespace Plan
variable {m : ℕ} (Z : Plan m)
def X := (∑ i, ∑ j, Z.a i j) / 2
def S : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j =>
  ((Z.d i : ℚ) * Z.d j / 6) + (if i = j then
    (7 - (Z.d i : ℚ)) - (2 + 7 * (Z.d i : ℚ) - ∑ t, (Z.g i t : ℚ)) / 6 +
      (∑ t, (Z.a i t : ℚ)) / 42 + (∑ t, (Z.b i t : ℚ)) / 48
    else -(Z.g i j : ℚ) - (Z.a i j : ℚ) / 7 - (Z.b i j : ℚ) / 48)
def Valid := Z.S.det = 0 ∧ ∀ i : Fin m, IsSquare (6 * (48:ℚ)^((59-m-Z.X)/2) * 7^Z.X *
  (Z.S.submatrix (Subtype.val : {j : Fin m // j ≠ i} → Fin m) (Subtype.val : {j : Fin m // j ≠ i} → Fin m)).det)
end Plan
end P58
