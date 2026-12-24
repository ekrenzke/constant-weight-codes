import Max58
import Iso58
open Finset
namespace P58.Design
variable (P : Design)

/-- Sum of the coordinates of a normalized kernel vector over the high
neighbours of low vertices. Isolated highs cost more but are rare. -/
private theorem oneHigh (x : Pt → ℚ) (hx : ∀ i, x i ≤ 1)
    (hh : ∀ h ∈ P.high, x h ≤ 2/7) (hk : ∀ h ∈ P.high, 7*x h = ∑ j ∈ P.gap h, x j)
    (hm : P.low.card = 8) (hu : ∀ i ∈ P.low, P.d i = 1)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54) :
    (∑ i ∈ P.low, ∑ h ∈ P.gap i ∩ P.high, x h) ≤ 192/49 := by
  have h1 (h) (hh' : h ∈ P.high) :
      49 * x h ≤ 9 + if h ∈ P.iso then 5 else 0 := by
    split
    · linarith [hh h hh']
    · rename_i hn
      have hk' : ¬ P.gap h ⊆ P.low := fun H => hn (mem_filter.mpr ⟨hh',H⟩)
      obtain ⟨k,hk1,hk2⟩ := not_subset.mp hk'
      have h2 : ∑ j ∈ (P.gap h).erase k, x j ≤ 1 := by
        exact (sum_le_sum (s := (P.gap h).erase k) (fun i _ => hx i)).trans
          (by simp [card_erase_of_mem hk1, P.twoGapHigh hh'])
      have h3 := hk h hh'
      rw [← add_sum_erase _ _ hk1] at h3
      linarith [hh k (mem_sdiff.mpr ⟨mem_univ _,hk2⟩)]
  have h2 : (∑ i ∈ P.low, (P.gap i ∩ P.high).card) = 18 := by
    have hc' (i) (hi : i ∈ P.low) : (P.gap i ∩ P.high).card + (P.gap i ∩ P.low).card = 9 := by
      rw [show P.gap i ∩ P.high = P.gap i \ P.low by ext; simp [high],
        card_sdiff_add_card_inter, P.card_gap, hu i hi]
    have := sum_congr rfl hc'
    rw [sum_add_distrib, hc, sum_const, smul_eq_mul, hm] at this
    omega
  have h3 : (∑ i ∈ P.low, (P.gap i ∩ P.iso).card) ≤ 6 := by
    have h3' : ∑ i ∈ P.low, (P.gap i ∩ P.iso).card =
        ∑ h ∈ P.iso, (P.low ∩ P.gap h).card := by
      simp_rw [inter_comm (P.gap _) P.iso, ← filter_mem_eq_inter, card_filter]
      rw [sum_comm]
      exact sum_congr rfl (fun h _ => sum_congr rfl (fun i _ => by simp only [P.symm_gap h i]))
    rw [h3']
    have hh' (h) (hi : h ∈ P.iso) : (P.low ∩ P.gap h).card = 2 := by
      rw [inter_eq_right.mpr (mem_filter.mp hi).2,P.twoGapHigh (mem_filter.mp hi).1]
    rw [sum_congr rfl hh', sum_const, smul_eq_mul]
    have := P.isoEight hm hu hc
    omega
  have hs (i : Pt) : 49 * ∑ h ∈ P.gap i ∩ P.high, x h ≤
      ((P.gap i ∩ P.high).card : ℚ) * 9 + ((P.gap i ∩ P.iso).card : ℚ) * 5 := by
    rw [mul_sum]
    refine (sum_le_sum (fun h hh' => h1 h (mem_inter.mp hh').2)).trans ?_
    rw [sum_add_distrib, ← sum_filter,
      show (P.gap i ∩ P.high).filter (fun h => h ∈ P.iso) = P.gap i ∩ P.iso by
        ext; simp [iso]; tauto]
    simp
  have := sum_le_sum (s := P.low) (fun i _ => hs i)
  rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul, ← Nat.cast_sum, ← Nat.cast_sum, h2] at this
  norm_num at this
  have hh' : ((∑ i ∈ P.low, (P.gap i ∩ P.iso).card : ℕ) : ℚ) ≤ 6 := by exact_mod_cast h3
  rw [Nat.cast_sum] at hh'
  linarith

private theorem oneLow (x : Pt → ℚ) (hx : ∀ i, x i ≤ 1)
    (hs : 54/7 ≤ ∑ i ∈ P.low, x i) (hm : P.low.card = 8)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54) :
    10/7 ≤ (∑ i ∈ P.low, ∑ j ∈ P.low \ insert i (P.gap i), x j) := by
  have h (i) (hi : i ∈ P.low) : 5/7 ≤ x i := by
    have h1 := sum_le_sum (s := P.low.erase i) (fun j _ => hx j)
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, hm] at h1
    rw [← add_sum_erase _ _ hi] at hs
    norm_num at h1; linarith
  have he (i) (hi : i ∈ P.low) :
      (P.low \ insert i (P.gap i)).card + (P.gap i ∩ P.low).card = 7 := by
    have hf : P.low ∩ insert i (P.gap i) = insert i (P.gap i ∩ P.low) := by
      ext; simp; grind
    have H := card_sdiff_add_card_inter P.low (insert i (P.gap i))
    rw [hf, card_insert_of_notMem (by simp [gap]), hm] at H
    omega
  have := sum_congr rfl he
  rw [sum_add_distrib, hc, sum_const, smul_eq_mul, hm] at this
  have he' : ∑ i ∈ P.low, (P.low \ insert i (P.gap i)).card = 2 := by omega
  have ht (i : Pt) : ((P.low \ insert i (P.gap i)).card : ℚ) * (5/7) ≤
      ∑ j ∈ P.low \ insert i (P.gap i), x j := by
    simpa using sum_le_sum (s := P.low \ insert i (P.gap i)) (fun j hj => h j (mem_sdiff.mp hj).1)
  have H := sum_le_sum (s := P.low) (fun i _ => ht i)
  rw [← sum_mul, ← Nat.cast_sum, he'] at H
  linarith

theorem oneCoveredAux (hm : P.low.card = 8) (hu : ∀ i ∈ P.low, P.d i = 1)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54)
    (x : Pt → ℚ) (hx : ∀ i, x i ≤ 1)
    (hh : ∀ h ∈ P.high, x h ≤ 2/7) (hk : ∀ h ∈ P.high, 7*x h = ∑ j ∈ P.gap h, x j)
    (hs : 54/7 ≤ ∑ i ∈ P.low, x i)
    (he : ∀ i ∈ P.low, 42*x i + 6*(∑ j ∈ P.low \ insert i (P.gap i), x j) =
      5*(∑ j ∈ P.low, x j)+6*(∑ h ∈ P.gap i ∩ P.high, x h)) : False := by
  have h1 := P.oneHigh x hx hh hk hm hu hc
  have h2 := P.oneLow x hx hs hm hc
  have h3 := sum_congr rfl he
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, hm, ← mul_sum] at h3
  norm_num at h3
  linarith

theorem oneCovered (hm : P.low.card = 8) (hu : ∀ i ∈ P.low, P.d i = 1)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54) (hd : P.M.det = 0) : False := by
  obtain ⟨x,hx,hh,hk,hs,he⟩ := P.maxEight hm hu hd
  exact P.oneCoveredAux hm hu hc x hx hh hk hs he

end P58.Design
#print axioms P58.Design.oneCovered
