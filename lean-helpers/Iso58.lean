import Matching58
open Finset
namespace P58.Design
variable (P : Design)

private theorem sumPairs {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype β]
    (A : Finset α) (F : α → Finset β) (G : β → Finset α) (h : ∀ i x, i ∈ G x ↔ x ∈ F i) :
    ∑ x, (A ∩ G x).card * ((A ∩ G x).card - 1) =
    ∑ i ∈ A, ∑ j ∈ A.erase i, (F i ∩ F j).card := by
  have H (i) : ∑ j ∈ A.erase i, (F i ∩ F j).card = ∑ x ∈ F i, (A.erase i ∩ G x).card := by
    simp_rw [← filter_mem_eq_inter, card_filter, h]
    rw [sum_comm]
  have E (i) : F i = univ.filter (fun x => x ∈ F i) := by simp
  simp_rw [H]
  conv_rhs => enter [2,i]; rw [E i, sum_filter]
  rw [sum_comm (s := A)]
  apply sum_congr rfl; intro x _
  rw [← sum_filter, show A.filter (fun i => x ∈ F i) = A ∩ G x by ext; simp [h]]
  conv_lhs => rw [← smul_eq_mul, ← sum_const]
  apply sum_congr rfl; intro i hi
  rw [show A.erase i ∩ G x = (A ∩ G x).erase i by ext; simp, card_erase_of_mem hi]

private theorem pairLow (hm : P.low.card = 8)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54) :
    ∑ x, (P.low ∩ P.R x).card * ((P.low ∩ P.R x).card - 1) ≤ 2 := by
  rw [sumPairs P.low P.T P.R (fun i x => P.inc x i)]
  have h (i) (hi : i ∈ P.low) :
      (P.gap i ∩ P.low).card + ∑ j ∈ P.low.erase i, (P.T i ∩ P.T j).card ≤ 7 := by
    rw [show P.gap i ∩ P.low = (P.low.erase i).filter (fun j => Disjoint (P.T i) (P.T j)) by
          ext; simp [gap, ne_comm]; tauto, card_filter, ← sum_add_distrib]
    calc
      _ ≤ ∑ _j ∈ P.low.erase i, 1 := by
        apply sum_le_sum; intro j hj
        split
        · rename_i hd; simp [disjoint_iff_inter_eq_empty.mp hd]
        · simpa using P.dualLin i j (mem_erase.mp hj).1.symm
      _ = 7 := by simp [card_erase_of_mem hi, hm]
  have H := sum_le_sum h
  rw [sum_add_distrib, hc, sum_const, smul_eq_mul, hm] at H
  omega

theorem isoEight (hm : P.low.card = 8) (hu : ∀ i ∈ P.low, P.d i = 1)
    (hc : ∑ i ∈ P.low, (P.gap i ∩ P.low).card = 54) : P.iso.card ≤ 3 := by
  have hs : ∑ x, (P.low ∩ P.R x).card = 56 := by
    have h (i) (hi : i ∈ P.low) : (P.T i).card = 7 := by
      have := hu i hi; unfold d at this; omega
    have he : ∑ x, (P.low ∩ P.R x).card = ∑ i ∈ P.low, (univ ∩ P.T i).card := by
      simp_rw [← filter_mem_eq_inter, card_filter, P.inc]; rw [sum_comm]
    simp_rw [he, univ_inter]; rw [sum_congr rfl h]; simp [hm]
  have hp : P.pureRows.card ≤ 3 := by
    have h : 2 * P.pureRows.card + 2 * ∑ x, (P.low ∩ P.R x).card ≤
        ∑ x, (2 + (P.low ∩ P.R x).card * ((P.low ∩ P.R x).card - 1)) := by
      rw [pureRows, card_filter, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro x _
      split
      · rename_i hd; simp [disjoint_iff_inter_eq_empty.mp hd]
      · simp only [mul_zero, zero_add]; generalize (P.low ∩ P.R x).card = a
        by_cases ha : a = 0
        · simp [ha]
        · nlinarith [Nat.sub_add_cancel (show 1 ≤ a by omega),
                     Nat.mul_sub_left_distrib a a 1, Nat.sub_add_cancel (show a * 1 ≤ a * a by nlinarith)]
    rw [hs, sum_add_distrib, sum_const, smul_eq_mul, card_univ, show Fintype.card Row = 58 by simp [Row]] at h
    have := P.pairLow hm hc
    omega
  have h : 2 * P.iso.card ≤ 6 := by
    calc
      _ = ∑ _i ∈ P.iso, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ P.iso, (P.pureRows ∩ P.T i).card * ((P.pureRows ∩ P.T i).card - 1) := by
        apply sum_le_sum; intro i hi
        obtain ⟨hh,hs'⟩ := mem_filter.mp hi
        have hh' := P.pureThrough hh
        rw [inter_eq_left.mpr hs', P.twoGapHigh hh] at hh'
        exact Nat.mul_le_mul (by omega : 2 ≤ _) (by omega : 1 ≤ _)
      _ ≤ ∑ i, (P.pureRows ∩ P.T i).card * ((P.pureRows ∩ P.T i).card - 1) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ ≤ 6 := by
        rw [sumPairs P.pureRows P.R P.T (fun x i => (P.inc x i).symm)]
        calc
          _ ≤ ∑ _x ∈ P.pureRows, 2 := by
            apply sum_le_sum; intro x hx
            exact (sum_le_sum (s := P.pureRows.erase x) (fun y hy => P.lin x y (mem_erase.mp hy).1.symm)).trans (by simp [card_erase_of_mem hx]; omega)
          _ ≤ 6 := by simp; omega
  omega
end P58.Design
#print axioms P58.Design.isoEight
