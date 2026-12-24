import Base44
open Finset Module WithLp
namespace Cap44

/-- Bessel's inequality applied to the rows of B and an orthonormal
basis of the given subspace of 6-eigenvectors. -/
theorem frob {ι : Type} [Fintype ι] (B : ι → ι → ℝ) (K : Submodule ℝ (ι → ℝ))
    (h : 3 ≤ finrank ℝ K) (g : ∀ x ∈ K, ∀ i, ∑ j, B i j * x j = 6 * x i) :
    108 ≤ ∑ i, ∑ j, B i j ^ 2 := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let L : Submodule ℝ (EuclideanSpace ℝ ι) := K.map e.toLinearMap
  have hd : 3 ≤ finrank ℝ L := (e.finrank_map_eq K).symm ▸ h
  let b := stdOrthonormalBasis ℝ L
  let v : Fin (finrank ℝ L) → EuclideanSpace ℝ ι := L.subtypeₗᵢ ∘ b
  have hv : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry L.subtypeₗᵢ
  have hinner (i : ι) (k : Fin (finrank ℝ L)) :
      inner ℝ (v k) (e (B i)) = 6 * v k i := by
    have mem : v k ∈ L := (b k).property
    obtain ⟨x, hx, he⟩ := mem
    rw [← he, PiLp.inner_apply]
    simpa [e, RCLike.inner_apply] using g x hx i
  have hrow (i : ι) : ∑ k, (6 * v k i)^2 ≤ ∑ j, B i j ^ 2 := by
    have r := hv.sum_inner_products_le (s := univ) (e (B i))
    rw [EuclideanSpace.real_norm_sq_eq] at r
    simp_rw [hinner] at r
    have eq : (e (B i)).ofLp = B i := rfl
    simp only [Real.norm_eq_abs, sq_abs, eq] at r
    exact r
  apply le_trans _ (sum_le_sum (s := univ) fun i _ => hrow i)
  rw [sum_comm]
  have hv1 (k : Fin (finrank ℝ L)) : ∑ i, (6 * v k i)^2 = 36 := by
    simp_rw [mul_pow, ← mul_sum, ← EuclideanSpace.real_norm_sq_eq, hv.1 k]
    norm_num
  simp_rw [hv1]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (3 : ℝ) ≤ finrank ℝ L := by exact_mod_cast hd
  linarith
end Cap44
#print axioms Cap44.frob
