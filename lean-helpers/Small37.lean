import Heavy37
import Mate37
import Big37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

/-- A rogue missing five or more lines forces enough high points for p37,
so every point on it has defect at most four. -/
private lemma notBig {A : Line} (ha : A ∈ P.C) (hu : 6 ≤ #(A ∩ P.U))
    (hm : 5 ≤ miss P.C A) : False := by
  have hn : Fintype.card Pt = 43 := Fintype.card_fin _
  have hr : A ∈ rogue P.C := mem_filter.mpr ⟨ha, by omega⟩
  have s := line P.pack ha
  rw [P.size] at s
  have w := P.pack.w _ ha
  have hv : 4 ≤ #P.V := by
    have t (i : Pt) (_ : i ∈ univ) :
        (1 : ℤ) + ((if i ∈ A then defect P.C i else 0) - (if i ∈ A then 1 else 0)) ≤
          defect P.C i + (if defect P.C i = 0 then 1 else 0) := by
      have := regular hn P.pack i
      split_ifs <;> omega
    have b := sum_le_sum t
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, hn, nsmul_eq_mul,
      ← sum_filter, filter_mem_eq_inter, univ_inter, ← ExtendPlane.count, filter_mem_eq_inter,
      univ_inter, sum_add_distrib, total hn P.pack, P.size, ← ExtendPlane.count] at b
    unfold V
    omega
  have t (i : Pt) (hi : i ∈ A) : defect P.C i ≤
      4 - 3 * (if i ∈ P.U then (1 : ℤ) else 0) := by
    by_cases h : i ∈ P.U
    · rw [ite_eq_left h, (mem_filter.mp h).2]; decide
    rw [ite_eq_right h]
    have := P.p37 hv (low hn P.pack hr hi).1
    have := split_defect (C := P.C) i
    have b : 0 < deg (rogue P.C) i := by
      unfold deg
      exact_mod_cast card_pos.mpr (show {B ∈ rogue P.C | i ∈ B}.Nonempty from
        ⟨A,mem_filter.mpr ⟨hr,hi⟩⟩)
    omega
  have b := sum_le_sum t
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← ExtendPlane.count, filter_mem_eq_inter] at b
  omega

private lemma degreeOfSmall {i : Pt} (hs : ∀ A ∈ P.C, i ∈ A → miss P.C A ≤ 1) :
    deg (rogue P.C) i = risk P.C i := by
  unfold deg risk rogue
  rw [ExtendPlane.count, sum_filter]
  apply sum_congr rfl
  intro A ha
  have := hs A ha
  have : 0 ≤ miss P.C A := by unfold miss; omega
  split_ifs <;> grind

theorem matDegree {i} (hi : i ∈ P.U) (h : P.Mat i) : deg (rogue P.C) i = 5 := by
  refine Eq.trans (P.degreeOfSmall ?_) (P.matFive hi h)
  intro A ha hai
  by_contra! hn
  obtain ⟨j,hj,hne,he⟩ := h
  obtain ⟨hu,hm⟩ := P.matBig hi hj hne he ha hai (by omega)
  exact P.notBig ha hu hm

#print axioms matDegree
end Cap37.State
