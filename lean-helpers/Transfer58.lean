import Base58
import Square58
open Finset
namespace P58.Design

/-- The explicit gap matrix is the corrected Gram matrix. -/
theorem squareM (P : Design) : P.M.det = 0 ∧ ∀ f : Fin 58 → Fin 59,
    IsSquare (6 * (P.M.submatrix f f).det) := by
  let A : Matrix Pt Row ℚ := Matrix.of fun i x => if x ∈ P.T i then 1 else 0
  have h (i : Pt) : ∑ j, A i j = 8 - (P.d i : ℚ) := by
    have hT : univ.filter (fun x => x ∈ P.T i) = P.T i := by ext; simp
    simp only [A, Matrix.of_apply, ← sum_filter, hT, sum_const, nsmul_eq_mul, mul_one]
    rw [d, Nat.cast_sub (P.col i)]
    norm_num
  have gram (i j : Pt) : (A * A.transpose) i j = ((P.T i ∩ P.T j).card : ℚ) := by
    have hT : (univ.filter fun x => x ∈ P.T i ∧ x ∈ P.T j) = P.T i ∩ P.T j := by ext; simp
    rw [← hT, Matrix.mul_apply, card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    by_cases hi : x ∈ P.T i <;> by_cases hj : x ∈ P.T j <;> simp [A, hi, hj]
  have he : P.M = Matrix.of fun i j => (A * A.transpose) i j - 1 +
      (P.d i : ℚ) * P.d j / 6 := by
    ext i j
    rw [M, Matrix.of_apply, Matrix.of_apply, gram]
    by_cases hij : i = j
    · subst j
      simp only [if_true, inter_self, d, Nat.cast_sub (P.col i)]
      norm_num
      <;> ring
    rw [if_neg hij]
    by_cases hg : Disjoint (P.T i) (P.T j)
    · simp [gap, hij, hg, disjoint_iff_inter_eq_empty.mp hg]
    · have he : (P.T i ∩ P.T j).card = 1 := by
        have h1 := P.dualLin i j hij
        have h0 : (P.T i ∩ P.T j).card ≠ 0 := fun e => hg
          (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e))
        omega
      simp [gap, hij, hg, he]
  rw [he]
  exact P58.square58 A (fun i => P.d i) h
end P58.Design
