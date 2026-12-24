import Rent58
/-! Combine the high-vertex and low-pair bounds. A nonzero kernel vector
must attain its largest absolute value at a low vertex, contradicting
strict positivity of the reduced form for 6 or 7 low vertices. -/
open Finset
namespace P58.Design
variable (P : Design)

private theorem item_form (x : Pt → ℚ) (i j : Pt) :
    P.item x i j = (P.pay i j : ℚ)*x i^2 + rent (P.d i)*x i^2*(P.miss i j : ℚ)
      + 21*P.d i*x i*(P.d j*x j) - 126*x i*(P.miss i j*x j) - P.countH i j*P.adjust i j x := by
  unfold item pay charge crossTerm adjust
  push_cast
  ring

private def rest (x : Pt → ℚ) (i : Pt) : ℚ :=
    ((diagLeft (P.d i) : ℚ) - ∑ j ∈ P.low.erase i, (P.pay i j : ℚ)) * x i^2

set_option maxHeartbeats 600000 in
private theorem row_form (x : Pt → ℚ) (i) (hi : i ∈ P.low)
    (eq : (7 - (P.d i : ℚ))*x i + P.d i/6 * (∑ j ∈ P.low, P.d j*x j) = ∑ j ∈ P.gap i, x j) :
    P.rest x i + (∑ j ∈ P.low.erase i, P.item x i j) =
    126*x i*(∑ h ∈ P.gap i ∩ P.high, x h) - ∑ h ∈ P.gap i ∩ P.high, P.cost i x (P.gap h ∩ P.low) := by
  have m : ∑ j ∈ P.low.erase i, (P.miss i j : ℚ) = (P.gap i ∩ P.low).card := by
    exact_mod_cast P.sumMiss i
  have b := P.max_card_split i
  qify at b
  rw [← P.max_sum_split i, ← add_sum_erase P.low _ hi] at eq
  simp_rw [P.item_form]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, m,
    ← mul_sum, ← mul_sum, P.miss_sum, P.cost_sum]
  unfold rest diagLeft
  push_cast
  linear_combination 126*x i*eq + (rent (P.d i) : ℚ)*x i^2*b

private theorem sum_item (x : Pt → ℚ) (hm : 6 ≤ P.low.card) (hm' : P.low.card ≤ 7) :
    0 ≤ ∑ i ∈ P.low, ∑ j ∈ P.low.erase i, P.item x i j := by
  have sw : (∑ i ∈ P.low, ∑ j ∈ P.low.erase i, P.item x i j) =
      (∑ i ∈ P.low, ∑ j ∈ P.low.erase i, P.item x j i) := by
    have f (i) : P.low.erase i = P.low.filter (· ≠ i) := by ext; simp [and_comm]
    simp_rw [f,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [ne_comm]
  have h : 0 ≤ ∑ i ∈ P.low, ∑ j ∈ P.low.erase i, (P.item x i j + P.item x j i) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => item_nonneg hm hm' x hi hj
  simp_rw [sum_add_distrib] at h
  linarith

theorem large (hm : 6 ≤ P.low.card) (hd : P.M.det = 0) : P.low.card = 8 := by
  obtain ⟨x,a,ha,ha',_,_,hh,eq⟩ := P.max_kernel hd
  by_contra h
  have hm' : P.low.card ≤ 7 := by
    have := (peerSum ha).2
    have := rentPos ha
    omega
  have r (i) (hi : i ∈ P.low) : (∑ j ∈ P.low.erase i, (P.pay i j : ℚ)) < (diagLeft (P.d i) : ℚ) := by
    exact_mod_cast budget hi hm hm'
  have pos : 0 < ∑ i ∈ P.low, P.rest x i := by
    apply sum_pos' (fun i hi => mul_nonneg (sub_nonneg.mpr (r i hi).le) (sq_nonneg (x i)))
    exact ⟨a,ha,mul_pos (sub_pos.mpr (r a ha)) (by simp [ha'])⟩
  have e := sum_congr rfl (fun i hi => P.row_form x i hi (eq i))
  rw [sum_add_distrib,sum_sub_distrib] at e
  linarith only [pos,e,P.sum_item x hm hm',P.highLump x hh]

#print axioms large
end P58.Design
