import Base44
open Finset Module
namespace Cap44.State
variable (P : State)

noncomputable def restrictLow : P.K →ₗ[ℝ] (↥P.L → ℝ) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma highGap {x : Pt → ℝ} (hx : x ∈ P.K) {i j : Pt}
    (hi : i ∉ P.L) (hj : j ∈ P.G i) : 6 * x i = x j - ∑ k, x k := by
  have hh : P.G i = {j} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
    (by rw [P.high i hi, card_singleton]) |>.symm
  rw [P.hiK x hx i hi,hh,sum_singleton]

lemma restrictInj : Function.Injective P.restrictLow := by
  intro x y he
  have low : ∀ i ∈ P.L, x.val i = y.val i := fun i hi => congrFun he ⟨i,hi⟩
  have hz : ∑ j, x.val j = ∑ j, y.val j := by
    have hs := sum_congr (s₁ := P.L) rfl low
    linarith [P.zeroL _ x.property, P.zeroL _ y.property]
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ P.L
  · exact low i hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(P.G i) by rw [P.high i hi]; decide)
  have ha := P.highGap x.property hi hj
  have hb := P.highGap y.property hi hj
  by_cases hl : j ∈ P.L
  · linarith [low j hl]
  · have hc := P.highGap x.property hl (P.sym j i hj)
    have hd := P.highGap y.property hl (P.sym j i hj)
    linarith

lemma lowAux {x : Pt → ℝ} (hx : x ∈ P.K) {i : Pt} (hi : i ∈ P.L) :
    ∑ j ∈ P.L ∩ P.G i, x j =
    5 * x i + (∑ k, x k) - (P.t i : ℝ) * x i / 6 + (P.t i : ℝ) * (∑ k, x k) / 6 := by
  have eq : (P.G i \ P.L : Finset Pt) ∪ (P.L ∩ P.G i) = P.G i := by
    ext; simp; tauto
  have dis : Disjoint (P.G i \ P.L) (P.L ∩ P.G i) := by
    exact disjoint_left.mpr fun j hj h => (mem_sdiff.mp hj).2 (mem_inter.mp h).1
  have hsub : ∑ j ∈ P.G i \ P.L, x j = (P.t i : ℝ) * ((x i - ∑ k, x k)/6) := by
    calc
      _ = ∑ _j ∈ P.G i \ P.L, ((x i - ∑ k, x k) / 6) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨hji,hj⟩ := mem_sdiff.mp hj
        linarith [P.highGap hx hj (P.sym j i hji)]
      _ = _ := by simp [t]
  have hsum := P.loK x hx i hi
  rw [← eq, sum_union dis,hsub] at hsum
  linarith

lemma lowWeight {x : Pt → ℝ} (hx : x ∈ P.K) :
    ∑ i ∈ P.L, ((P.t i : ℝ) + (42 + P.T)/35) * x i = 0 := by
  have hc (i : Pt) (hi : i ∈ P.L) : (#(P.L ∩ P.G i) : ℝ) = 7 - (P.t i : ℝ) := by
    have he : #(P.L ∩ P.G i) + P.t i = 7 := by
      rw [inter_comm, add_comm]; unfold t
      rw [card_sdiff_add_card_inter, P.low i hi]
    exact eq_sub_of_add_eq (by exact_mod_cast he)
  have he : ∑ i ∈ P.L, (5 * x i + (∑ k, x k) - (P.t i : ℝ) * x i / 6 +
      (P.t i : ℝ) * (∑ k, x k) / 6) = ∑ i ∈ P.L, (7 - (P.t i : ℝ)) * x i := by
    calc
      _ = ∑ i ∈ P.L, ∑ j ∈ P.L ∩ P.G i, x j := sum_congr rfl fun i hi => (P.lowAux hx hi).symm
      _ = ∑ i ∈ P.L, ∑ j ∈ P.L, if j ∈ P.G i then x j else 0 := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter]; congr 1
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, ← hc i hi]
        have hh : P.L.filter (fun j => i ∈ P.G j) = P.L ∩ P.G i := by
          ext j; simp only [mem_filter, mem_inter]
          exact and_congr_right fun _ => ⟨P.sym _ _, P.sym _ _⟩
        rw [hh]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, ← mul_sum,
      sum_const, P.size, nsmul_eq_mul, sub_mul, P.zeroL _ hx] at he
  rw [show (∑ i ∈ P.L, ((P.t i : ℝ) + (42 + P.T) / 35) * x i) =
      (∑ i ∈ P.L, (P.t i : ℝ) * x i) + (42 + P.T)/35 * ∑ i ∈ P.L, x i by
      simp only [add_mul, sum_add_distrib, mul_sum], P.zeroL _ hx]
  unfold T
  linarith

lemma lowSum {x : Pt → ℝ} (hx : x ∈ P.K) {i : Pt} (hi : i ∈ P.L) :
    ∑ j ∈ P.L, P.B i j * x j = 6 * x i := by
  have hb : ∑ j ∈ P.L, P.beta * ((P.t j : ℝ) + (42 + P.T)/35) * x j = 0 := by
    simp only [mul_assoc, ← mul_sum, P.lowWeight hx, mul_zero]
  simp only [B, sub_mul, sum_sub_distrib, hb]
  have inter : P.L.filter (fun j => j ∈ P.G i) = P.L ∩ P.G i := by ext; simp
  simp only [add_mul, ite_mul, zero_mul, one_mul, sum_add_distrib]
  rw [← sum_filter, inter, sum_ite_eq' _ i, ite_eq_left hi, ← mul_sum,P.zeroL x hx]
  linarith [P.lowAux hx hi]

theorem eigen : ∃ K : Submodule ℝ (↥P.L → ℝ), 3 ≤ finrank ℝ K ∧ ∀ x ∈ K,
    ∀ i : ↥P.L, ∑ j : ↥P.L, P.B i j * x j = 6 * x i := by
  refine ⟨LinearMap.range P.restrictLow, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj P.restrictInj]
    exact P.dimK
  · rintro x ⟨y,rfl⟩ i
    change ∑ j ∈ P.L.attach, P.B i j.val * y.val j.val = 6 * y.val i.val
    rw [sum_attach P.L (fun j => P.B i j * y.val j)]
    exact P.lowSum y.property i.property

end Cap44.State
