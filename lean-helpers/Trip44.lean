import Base44
namespace Cap44
open Finset

theorem tripleBound (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (S : Finset Pt) (F : Fam)
    (hf : F ⊆ C) (hs : ∀ A ∈ F, #(A ∩ S) = 3) : 9 * #F ≤ #S * (#F + 2) := by
  let f (i : Pt) (A : Finset Pt) : ℕ := if i ∈ A then 1 else 0
  let d (i : Pt) := ∑ A ∈ F, f i A
  have hf1 (A : Finset Pt) : ∑ i ∈ S, f i A = #(A ∩ S) := by
    unfold f
    rw [← card_filter, filter_mem_eq_inter, inter_comm]
  have hd : ∑ i ∈ S, d i = #F * 3 := by
    unfold d
    rw [sum_comm]
    exact sum_const_nat (fun A ha => (hf1 A).trans (hs A ha))
  have hpair (A B : Finset Pt) (ha : A ∈ F) (hb : B ∈ F) :
      ∑ i ∈ S, f i A * f i B ≤ 1 + if B = A then 2 else 0 := by
    have he : ∑ i ∈ S, f i A * f i B = #((A ∩ B) ∩ S) := by
      rw [← hf1]
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ A <;> simp [f,h]
    rw [he]
    by_cases e : B = A
    · simp [e, hs A ha]
    rw [if_neg e, add_zero]
    apply (card_le_card inter_subset_left).trans
    have hm := (hc.2 A (hf ha) B (hf hb) (Ne.symm e)).trans (card_union_le _ _)
    rw [card_sdiff, card_sdiff, inter_comm B A, hc.1 A (hf ha), hc.1 B (hf hb)] at hm
    omega
  have hd2 : ∑ i ∈ S, (d i)^2 ≤ #F * (#F + 2) := by
    simp_rw [pow_two, d, sum_mul, mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _A ∈ F, (#F + 2) := by
        refine sum_le_sum fun A ha => ?_
        rw [sum_comm]
        refine (sum_le_sum (fun B hb => hpair A B ha hb)).trans ?_
        simp [sum_add_distrib,ha]
      _ = _ := by simp
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => 1 : Pt → ℕ) d
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one,hd] at cs
  by_cases hz : #F = 0
  · simp [hz]
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  exact (show #F * (9 * #F) = (#F * 3)^2 by ring).le.trans <| cs.trans <|
    (Nat.mul_le_mul_left _ hd2).trans (by simp [mul_left_comm])
end Cap44
#print axioms Cap44.tripleBound
