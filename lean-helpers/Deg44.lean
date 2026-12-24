import Base44
import Lift31

namespace Cap44
open Finset

private theorem six43 : CWBounds.UpperBound 43 12 6 7 := by
  intro C h
  have dis : (↑C : Set (Finset (Fin 43))).PairwiseDisjoint id := by
    intro A ha B hb ne
    change Disjoint A B
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    have hm := (h.2 A ha B hb ne).trans (card_union_le _ _)
    rw [card_sdiff, card_sdiff, inter_comm B, h.1 A ha, h.1 B hb] at hm
    omega
  have hu := card_le_card (subset_univ (C.biUnion id))
  have he : ∑ x ∈ C, #(id x) = #C * 6 := sum_const_nat (fun A ha => h.1 A ha)
  rw [card_biUnion dis, card_univ, Fintype.card_fin, he] at hu
  omega

variable (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (hs : #C = 41)
include hc hs

theorem deg44 : ∀ i, deg C i = 6 ∨ deg C i = 7 := by
  intro i
  have hhi : #(C.filter (i ∈ ·)) ≤ 7 := by
    simpa using CWJohnson.slice (k:=1) six43 hc i
  have hlo : #(C.filter (i ∉ ·)) ≤ 35 := by
    simpa using CWJohnson.slice (k:=0) Cap31.seven43 hc i
  have ht := card_filter_add_card_filter_not (s:=C) (fun A => i ∈ A)
  unfold deg
  omega

theorem size44 : #(lows C) = 21 := by
  have ht : ∑ i : Pt, deg C i = #C * 7 := by
    simp_rw [deg, card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A ha
    rw [← card_filter, filter_mem_eq_inter, univ_inter, hc.1 A ha]
  have he : ∑ i : Pt, (deg C i + if deg C i = 6 then 1 else 0) = #(univ : Finset Pt) * 7 := by
    apply sum_const_nat
    intro i _
    rcases deg44 C hc hs i with h|h <;> simp [h]
  rw [sum_add_distrib, ht, ← card_filter, card_univ, Fintype.card_fin] at he
  unfold lows
  omega
end Cap44
#print axioms Cap44.size44
