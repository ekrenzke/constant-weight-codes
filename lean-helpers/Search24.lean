import Bit24
namespace Rook.Search
set_option maxHeartbeats 0
set_option maxRecDepth 50000
open Finset

def run (A m n c d : Nat) (L : List Nat) : Nat → Nat → Nat → Nat → Bool
| 0, _, _, _ => false
| f+1, z, r, a =>
  if r == 0 then L.contains a else
  if c < r && trim (r-c-1) (z &&& m) == 0 then true else
  if d < r && trim (r-d-1) (z &&& n) == 0 then true else
  if trim (r-1) z == 0 then true else
  let y := z &&& (z-1)
  let i := (z-y).log2
  run A m n c d L f (y &&& ((A >>> (i*320)) &&& (2^320-1))) (r-1) (a+2^i) &&
  run A m n c d L f y r a

theorem bound {z m c r : Nat} {s : Finset Nat} {P : Nat → Prop} [DecidablePred P]
    (hit : ∀ i ∈ s, z.testBit i) (hm : ∀ i ∈ s, ¬ P i → m.testBit i)
    (hc : (s.filter P).card ≤ c) (hr : r = s.card) :
    (decide (c < r) && trim (r-c-1) (z &&& m) == 0) = false := by
  by_cases h : c < r
  · have ht : r-c-1 < (s.filter fun i => ¬ P i).card := by
      have := card_filter_add_card_filter_not (s := s) P
      omega
    have hz := trim_nonzero (r-c-1) (z &&& m) _ (by
      intro i hi
      obtain ⟨hi,hni⟩ := mem_filter.mp hi
      simp [Nat.testBit_and,hit i hi,hm i hi hni]) ht
    simp [h,hz]
  · simp [h]

theorem sound {A m n c d : Nat} {L : List Nat} {P Q : Nat → Prop}
    [DecidablePred P] [DecidablePred Q]
    (f z r a : Nat) (s : Finset Nat)
    (hit : ∀ i ∈ s, z.testBit i) (hm : ∀ i ∈ s, ¬ P i → m.testBit i)
    (hn : ∀ i ∈ s, ¬ Q i → n.testBit i) (hc : (s.filter P).card ≤ c)
    (hd : (s.filter Q).card ≤ d) (hr : r = s.card)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A >>> (i*320)) &&& (2^320-1)).testBit j)
    (h : run A m n c d L f z r a = true) : a + ∑ i ∈ s, 2^i ∈ L := by
  induction f generalizing z r a s with
  | zero => simp [run] at h
  | succ f ih =>
    rw [run] at h
    by_cases hr0 : r = 0
    · have hs := card_eq_zero.mp (hr.symm.trans hr0)
      simp [hr0] at h
      simpa [hs] using h
    have hnz := trim_nonzero (r-1) z s hit (by omega)
    simp only [bound hit hm hc hr, bound hit hn hd hr, beq_iff_eq, hr0, hnz,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    let y := z &&& (z-1)
    let i := (z-y).log2
    by_cases hi : i ∈ s
    · rw [← add_sum_erase _ _ hi, ← add_assoc]
      apply ih _ _ _ _ _ _ _ _ _ _ _ h.1
      · intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        rw [Nat.testBit_and,keep (hit j hj) hne,he i hi j hj hne.symm];rfl
      · exact fun j hj => hm j (mem_of_mem_erase hj)
      · exact fun j hj => hn j (mem_of_mem_erase hj)
      · exact le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) hc
      · exact le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) hd
      · rw [card_erase_of_mem hi,hr]
      · exact fun j hj k hk => he j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)
    · exact ih y r a s (fun j hj => keep (hit j hj) (by rintro rfl; contradiction)) hm hn hc hd hr he h.2

end Rook.Search
#print axioms Rook.Search.sound
