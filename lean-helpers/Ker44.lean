import Base44
open Finset Module
namespace Cap44
variable (C : Fam)

theorem ker44 (hc : CWBounds.IsCode 44 12 7 C) (hs : #C = 41) :
    ∃ K : Submodule ℝ (Pt → ℝ), 3 ≤ finrank ℝ K ∧ ∀ x ∈ K, Van C x := by
  let f : (Pt → ℝ) →ₗ[ℝ] (↥C → ℝ) := {
    toFun := fun x A => ∑ i ∈ A.val, x i
    map_add' := by intros; ext; simp [sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_sum] }
  refine ⟨LinearMap.ker f, ?_, ?_⟩
  · have h := LinearMap.finrank_range_add_finrank_ker f
    have h' := Submodule.finrank_le (LinearMap.range f)
    simp [Pt, hs] at h h' ⊢
    omega
  · intro x hx A ha
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨A, ha⟩

theorem zero44 (hd : ∀ i, deg C i = 6 ∨ deg C i = 7) (x : Pt → ℝ) (hx : Van C x) :
    ∑ i ∈ lows C, x i = 7 * ∑ i, x i := by
  have h : (∑ A ∈ C, ∑ i : Pt, if i ∈ A then x i else 0) = 0 := by
    refine sum_eq_zero fun A ha => ?_
    rw [← sum_filter]
    simpa using hx A ha
  rw [sum_comm] at h
  unfold lows
  rw [sum_filter, mul_sum]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans (b := -(∑ i : Pt, ∑ A ∈ C, if i ∈ A then x i else 0)) ?_ (by rw [h, neg_zero])
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (if deg C i = 6 then x i else 0) - 7 * x i = -((deg C i : ℝ) * x i)
  rcases hd i with hi | hi <;> norm_num [hi]; ring
end Cap44
#print axioms Cap44.ker44
#print axioms Cap44.zero44
