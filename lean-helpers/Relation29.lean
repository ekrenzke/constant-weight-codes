import Cubic29
namespace P29
open Finset
namespace Design
open Matrix Module
open scoped Classical

private lemma restrictRank {ι : Type} [Fintype ι] (f : (B → K) →ₗ[K] (ι → K))
    (S : Submodule K (B → K)) :
    finrank K (S.map f) + finrank K ↥(S ⊓ f.ker) = finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.comp S.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    (Submodule.equivMapOfInjective S.subtype S.subtype_injective _).finrank_eq,
    Submodule.map_comap_subtype] at h
  exact h

-- The exceptional differences give rank at least seven on ker X, while
-- the regular rows in ker X are annihilated by all these differences.
private lemma rankBound (X : Matrix R B K) (T : Matrix F B K)
    (xx : (X * Xᵀ).rank ≤ 1) (tx : T * Xᵀ = 0) (xt : X * Tᵀ = 0)
    (tt : 7 ≤ (T * Tᵀ).rank) : 5 ≤ finrank K Xᵀ.mulVecLin.ker := by
  have h1 := restrictRank X.mulVecLin Xᵀ.mulVecLin.range
  have h2 := restrictRank T.mulVecLin X.mulVecLin.ker
  have h3 := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have h4 := LinearMap.finrank_range_add_finrank_ker Xᵀ.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at h3 h4
  have h5 := Matrix.rank_transpose X
  have h6 : Tᵀ.mulVecLin.range ≤ X.mulVecLin.ker := by
    rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, xt]; simp
  have h7 : Xᵀ.mulVecLin.range ≤ T.mulVecLin.ker := by
    rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, tx]; simp
  have h8 := Submodule.finrank_mono (Submodule.map_mono (f := T.mulVecLin) h6)
  have h9 : Xᵀ.mulVecLin.range ⊓ X.mulVecLin.ker ≤ X.mulVecLin.ker ⊓ T.mulVecLin.ker :=
    le_inf inf_le_right (inf_le_left.trans h7)
  have h10 := Submodule.finrank_mono h9
  unfold Matrix.rank at xx tt h5
  rw [mulVecLin_mul, LinearMap.range_comp] at xx tt
  omega

variable (D : Design)
private def neighbors (i : F) := univ.filter fun j => i ≠ j ∧ (D.Y i ∩ D.Y j).card = 1

private lemma countInter {ι : Type} [Fintype ι] (Z : ι → Finset B) (S : Finset B) :
    ∑ j, (Z j ∩ S).card = ∑ b ∈ S, (univ.filter fun j => b ∈ Z j).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter]
  congr 1
  ext b; simp [and_comm]

private lemma degThree (i : F) : (D.neighbors i).card = 3 := by
  have h := sum_congr (s₁ := D.Y i) rfl (fun b _ => D.wt b)
  rw [sum_add_distrib, ← countInter, ← countInter, sum_const, smul_eq_mul, D.exc] at h
  have hx : ∑ j, (D.X j ∩ D.Y i).card = 21 := by simp [D.xy, R]
  have hy : ∑ j, (D.Y j ∩ D.Y i).card = 6 + (D.neighbors i).card := by
    have he (j : F) : (D.Y j ∩ D.Y i).card =
        (if j = i then 6 else 0) + (if j ∈ D.neighbors i then 1 else 0) := by
      by_cases hji : j = i
      · subst j; simp [neighbors, D.exc]
      have hh := D.yy i j (Ne.symm hji)
      simp only [inter_comm (D.Y j), ite_eq_right hji, neighbors, mem_filter, mem_univ, true_and,
        Ne, Ne.symm hji, not_false_eq_true, zero_add]
      split <;> omega
    simp_rw [he, sum_add_distrib]
    simp
  omega

private def row (S : Finset B) (b : B) : K := if b ∈ S then 1 else 0
private def regMat : Matrix R B K := Matrix.of fun i => row (D.X i)
private def diffMat : Matrix F B K := Matrix.of fun i => row (D.Y i) - row (D.X 0)

private lemma dotRow (S T : Finset B) : row S ⬝ᵥ row T = ((S ∩ T).card : K) := by
  unfold dotProduct
  rw [← sum_boole (fun b => b ∈ S ∩ T) univ |>.trans (by simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] :
    ((univ.filter fun b => b ∈ S ∩ T).card : K) = ((S ∩ T).card : K))]
  apply sum_congr rfl
  intro b _
  by_cases hs : b ∈ S <;> simp [row, hs]

private lemma dotXX (i j : R) : row (D.X i) ⬝ᵥ row (D.X j) = 1 := by
  rw [dotRow]
  by_cases hij : i = j
  · subst j; rw [inter_self, D.reg]; decide
  rw [D.xx i j hij, Nat.cast_one]

private lemma dotXY (i : R) (j : F) : row (D.X i) ⬝ᵥ row (D.Y j) = 1 := by
  rw [dotRow, D.xy, Nat.cast_one]

private lemma dotYX (i : F) (j : R) : row (D.Y i) ⬝ᵥ row (D.X j) = 1 := by
  rw [dotProduct_comm, D.dotXY]

private lemma dotYY (i j : F) : row (D.Y i) ⬝ᵥ row (D.Y j) - 1 = cubicMat D.neighbors i j := by
  rw [dotRow, cubicMat, of_apply]
  simp only [neighbors, mem_filter, mem_univ, true_and]
  by_cases hij : i = j
  · subst j; rw [inter_self, D.exc, ite_eq_right (by simp)]; decide
  have h := D.yy i j hij
  rcases Nat.eq_zero_or_pos (D.Y i ∩ D.Y j).card with he|he
  · simp [he]
  · have he' : (D.Y i ∩ D.Y j).card = 1 := by omega
    simp [he', hij]

private lemma dimRel : 5 ≤ finrank K D.rel := by
  have hk : D.rel = D.regMatᵀ.mulVecLin.ker := by
    ext v
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ b, ∑ i ∈ D.x b, v i = 0) ↔ ∀ b, ∑ i, row (D.X i) b * v i = 0
    simp [x, row, sum_filter, ite_mul]
  rw [hk]
  apply rankBound D.regMat D.diffMat
  · have h : D.regMat * D.regMatᵀ = vecMulVec (fun _ => 1) (fun _ => 1) := by
      ext i j
      change row (D.X i) ⬝ᵥ row (D.X j) = 1 * 1
      rw [D.dotXX, one_mul]
    rw [h]; apply rank_vecMulVec_le
  · ext i j
    change (row (D.Y i) - row (D.X 0)) ⬝ᵥ row (D.X j) = 0
    rw [sub_dotProduct, D.dotXX, D.dotYX, sub_self]
  · ext i j
    change row (D.X i) ⬝ᵥ (row (D.Y j) - row (D.X 0)) = 0
    rw [dotProduct_sub, D.dotXX, D.dotXY, sub_self]
  · have h : D.diffMat * D.diffMatᵀ = cubicMat D.neighbors := by
      ext i j
      change (row (D.Y i) - row (D.X 0)) ⬝ᵥ (row (D.Y j) - row (D.X 0)) = _
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, D.dotXX, D.dotXY, D.dotYX,
          sub_self, sub_zero, D.dotYY]
    rw [h]
    refine cubic _ ?_ ?_ D.degThree
    · simp [neighbors]
    · intro i j; simp [neighbors, inter_comm (D.Y j), ne_comm]

theorem relBig : 243 ≤ Fintype.card D.rel := by
  rw [Module.card_eq_pow_finrank (K := K), ZMod.card]
  exact (by decide : 243 ≤ 3 ^ 5).trans (Nat.pow_le_pow_right (by decide) D.dimRel)
end Design
end P29
