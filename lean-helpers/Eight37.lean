import Base37

namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

/-- A line with all seven points of defect at least two forces eight
points of defect zero forming the forbidden fixture on the core. -/
theorem eight {A : Line} (ha : A ∈ P.C) (hw : A ⊆ P.W) : False := by
  have hn : Fintype.card Pt = 43 := Fintype.card_fin _
  have h := P.pack
  have hk : 43 - (#P.C : ℤ) = 6 := by rw [P.size]; norm_num
  have dh (i : Pt) (hi : i ∈ A) : 2 ≤ defect P.C i := (mem_filter.mp (hw hi)).2
  have hm : 8 ≤ miss P.C A := by
    have t := sum_le_sum (s := A) dh
    rw [line h ha, hk, sum_const, nsmul_eq_mul, h.w _ ha] at t
    omega
  have he := miss_bound h ha
  unfold energy at he
  let e (i : Pt) := defect P.C i * (defect P.C i - 2) + defect P.C i -
      2 * (if i ∈ A then 1 else 0 : ℤ)
  have nn (i : Pt) (_hi : i ∈ (univ : Line)) : 0 ≤ e i := by
    dsimp only [e]
    by_cases hi : i ∈ A
    · rw [if_pos hi]
      have := dh i hi
      have := mul_nonneg (regular hn h i) (show 0 ≤ defect P.C i - 2 by omega)
      omega
    rw [if_neg hi]
    have hr := regular hn h i
    by_cases hz : defect P.C i = 0
    · simp [hz]
    have t := mul_nonneg hr (show 0 ≤ defect P.C i - 1 by omega)
    linarith only [t]
  have le : ∑ i, e i ≤ 0 := by
    have m := moments hn h
    rw [hk] at m
    have c : ∑ i : Pt, (if i ∈ A then 1 else 0 : ℤ) = 7 := by
      rw [← ExtendPlane.count, filter_mem_eq_inter, univ_inter, h.w _ ha]
      norm_num
    dsimp only [e]
    rw [sum_sub_distrib, sum_add_distrib, total hn h, hk, ← mul_sum, c]
    omega
  have pt (i : Pt) : (if defect P.C i = 0 then 1 else 0 : ℤ) =
      1 - defect P.C i + (if i ∈ A then 1 else 0) := by
    have b := (single_le_sum (f := e) nn (mem_univ i)).trans le
    dsimp only [e] at b
    have r := regular hn h i
    by_cases hi : i ∈ A
    · rw [if_pos hi] at b ⊢
      have d := dh i hi
      have t := mul_nonneg r (show 0 ≤ defect P.C i - 2 by omega)
      split <;> omega
    rw [if_neg hi] at b ⊢
    have t : defect P.C i ≤ 1 := by
      by_contra! h'
      have := mul_nonneg r (show 0 ≤ defect P.C i - 2 by omega)
      omega
    split <;> omega
  have formula (s : Line) : (#(P.V ∩ s) : ℤ) =
      #s - ∑ i ∈ s, defect P.C i + (#(s ∩ A) : ℤ) := by
    have eq : P.V ∩ s = {i ∈ s | defect P.C i = 0} := by ext; simp [V,and_comm]
    rw [eq, ExtendPlane.count]
    simp_rw [pt, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    rw [← ExtendPlane.count, filter_mem_eq_inter]
  apply impossible (H:=core P.C) (V:=P.V)
  refine ⟨pack_core h,fun B hb D hd => core_hit h (mem_filter.mp hb).1 hd,?_,?_,?_⟩
  · have t := formula univ
    rw [inter_univ, card_univ, hn, total hn h, hk, univ_inter, h.w _ ha] at t
    omega
  · intro B hb
    have hz := (mem_filter.mp hb).2
    have hb' := (mem_filter.mp hb).1
    have ne : A ≠ B := by intro eq; subst B; omega
    have t := formula B
    rw [line h hb', hz, hk, h.w _ hb', inter_comm B A, core_hit h ha hb ne] at t
    omega
  · intro i hi
    exact singleton_extra hn (pack_core h) (high hn h (mem_filter.mp hi).2)

end Cap37.State
