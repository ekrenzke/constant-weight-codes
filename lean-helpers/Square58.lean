import Mathlib

namespace P58
open Matrix

private def P : Matrix (Fin 58) (Fin 58) ℚ :=
  1 + replicateCol Unit (fun _ : Fin 58 => (1 : ℚ)) * replicateRow Unit (fun _ : Fin 58 => (-1 : ℚ)/64)

private theorem detP : P.det = 6/64 := by
  rw [P, det_one_add_replicateCol_mul_replicateRow]
  norm_num [dotProduct, Finset.sum_const]

/-- Right multiplication by P turns each corrected entry `A i j - d i / 6` into `A i j - 1/8`. -/
private theorem factor (A : Matrix (Fin 59) (Fin 58) ℚ) (d : Fin 59 → ℚ)
    (h : ∀ i, ∑ j, A i j = 8 - d i) :
    let B := Matrix.of fun i (j : Fin 58) => A i j - d i / 6
    (Matrix.of fun i j => (A * A.transpose) i j - 1 + d i * d j / 6) = B * P * B.transpose := by
  intro B
  have hP (i j) : (B * P) i j = A i j - 1/8 := by
    rw [P, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, ← Matrix.mul_assoc]
    simp [B, Matrix.mul_apply, Finset.sum_sub_distrib, h]
    ring
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [hP, transpose_apply, B, of_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num
  ring

theorem square58 (A : Matrix (Fin 59) (Fin 58) ℚ) (d : Fin 59 → ℚ)
    (h : ∀ i, ∑ j, A i j = 8 - d i) :
    let M := Matrix.of fun i j => (A * A.transpose) i j - 1 + d i * d j / 6
    M.det = 0 ∧ ∀ f : Fin 58 → Fin 59, IsSquare (6 * (M.submatrix f f).det) := by
  dsimp only
  rw [factor A d h]
  let B := Matrix.of fun i (j : Fin 58) => A i j - d i / 6
  constructor
  · by_contra hn
    have hr := (rank_mul_le_left (B * P) B.transpose).trans (rank_le_card_width _)
    rw [rank_of_det_ne_zero hn] at hr
    norm_num at hr
  · intro f
    let C := B.submatrix f id
    have he : (B * P * B.transpose).submatrix f f = C * P * C.transpose := by
      ext i j
      simp [Matrix.mul_apply, C]
    rw [he, Matrix.det_mul, Matrix.det_mul, detP, det_transpose]
    exact ⟨6 / 8 * C.det, by ring⟩

end P58
#print axioms P58.square58
