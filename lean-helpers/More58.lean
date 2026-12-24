import Max58
open Finset
namespace P58.Design
variable (P : Design)

theorem gap_even : Even (∑ i ∈ P.low, (P.gap i ∩ P.low).card) := by
  let f (i j : Pt) : ℕ := if i < j ∧ j ∈ P.gap i then 1 else 0
  refine ⟨∑ i ∈ P.low, ∑ j ∈ P.low, f i j, ?_⟩
  have sw := sum_comm (s := P.low) (t := P.low) (f := f)
  rw [sw, ← sw, show ∀ a : ℕ, a + a = a + a from fun _ => rfl]
  conv_rhs => rhs; rw [sw]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [show P.gap i ∩ P.low = P.low.filter (· ∈ P.gap i) by ext; simp [and_comm],
    card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [f,h,not_lt.mpr h.le]
  · subst j; simp [f, P.max_not_gap]
  · simp [f,h,not_lt.mpr h.le, P.symm_gap i j]

theorem more (hm : P.low.card = 8) (hu : ∀ i ∈ P.low, P.d i = 1)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card ≤ 53) (hd : P.M.det = 0) : False := by
  obtain ⟨x,le,hb,_,lb,eq⟩ := P.maxEight hm hu hd
  obtain ⟨k,hk⟩ := P.gap_even
  let C (i : Pt) := P.low \ insert i (P.gap i)
  have hC (i j) : j ∈ C i ↔ j ∈ P.low ∧ j ≠ i ∧ j ∉ P.gap i := by simp [C]
  have pts (i) (hi : i ∈ P.low) (j) (hj : j ∈ C i) : 12/7 ≤ x i + x j := by
    obtain ⟨hl,hn,_⟩ := (hC i j).mp hj
    have hs : ({i,j} : Finset Pt) ⊆ P.low := by intro l hh; simp at hh; rcases hh with rfl|rfl <;> assumption
    have hv := sum_sdiff (f := x) hs
    have t := sum_le_card_nsmul (P.low \ {i,j}) x 1 (fun l _ => le l)
    rw [card_sdiff_of_subset hs,hm,card_insert_of_notMem (by simp [hn.symm]),card_singleton] at t
    simp [hn.symm] at hv
    norm_num at t
    linarith
  have sw : ∑ i ∈ P.low, ∑ j ∈ C i, x i = ∑ i ∈ P.low, ∑ j ∈ C i, x j := by
    have cc (i) : C i = P.low.filter (fun j => j ≠ i ∧ j ∉ P.gap i) := by ext; simp [hC]
    simp_rw [cc, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp [P.symm_gap i j, ne_comm]
  have pt (i) (hi : i ∈ P.low) : (C i).card*(12/7 : ℚ) ≤ (∑ j ∈ C i, x i)+(∑ j ∈ C i, x j) := by
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul] using sum_le_sum (pts i hi)
  have b := sum_le_sum pt
  rw [sum_add_distrib, sw, ← sum_mul, ← Nat.cast_sum] at b
  have c : (∑ i ∈ P.low, (P.gap i ∩ P.low).card) + (∑ i ∈ P.low, (C i).card) = 56 := by
    rw [← sum_add_distrib]
    trans ∑ _i ∈ P.low, 7
    · apply sum_congr rfl
      intro i hi
      unfold C
      have := P.max_counts i hi
      omega
    simp [hm]
  have c' : 4 ≤ ∑ i ∈ P.low, (C i).card := by omega
  have r (i) (hi : i ∈ P.low) :
      42*x i + 6*(∑ j ∈ C i, x j) ≤ 5*(∑ j ∈ P.low, x j) + (2 + (C i).card : ℚ)*(12/7) := by
    have t := sum_le_card_nsmul (P.gap i ∩ P.high) x (2/7) fun h hh => hb h (mem_inter.mp hh).2
    have u := P.max_card_split i
    rw [hu i hi] at u
    have v : (P.gap i ∩ P.high).card = 2 + (C i).card := by
      unfold C
      have := P.max_counts i hi
      omega
    rw [nsmul_eq_mul, v, Nat.cast_add] at t
    rw [show C i = _ from rfl, eq i hi]
    linarith only [t]
  have rr := sum_le_sum r
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, ← sum_mul,
      sum_add_distrib, sum_const, nsmul_eq_mul, hm, ← Nat.cast_sum] at rr
  qify at c'
  push_cast at rr
  push_cast at b
  linarith only [rr,b,c',lb]

#print axioms more
end P58.Design
