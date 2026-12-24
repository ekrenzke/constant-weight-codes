import Search24
import Sol24
import Lit24
namespace Rook.Search
set_option maxHeartbeats 0
set_option maxRecDepth 50000
open Finset

def first (k : Fin 3) : Nat := ![44,33,34] k
def second (k : Fin 3) : Nat := ![44,86,84] k

def branch (k : Fin 3) (i : Nat) : Bool :=
  run (lit24 k) (2^(first k)-1) (2^(second k)-1) (if k=0 then 5 else 8) (if k=0 then 5 else 4)
    (sols24 k) 321 (((2^320-1) ^^^ (2^(i+1)-1)) &&& ((lit24 k >>> (i*320)) &&& (2^320-1))) 11 (2^i)

def check (k : Fin 3) (l : List Nat) : Prop := l.all (branch k) = true
instance (k l) : Decidable (check k l) := inferInstanceAs (Decidable (_ = true))

theorem combine {k : Fin 3} {l r : List Nat} (h : check k l) (g : check k r) : check k (l ++ r) := by
  unfold check at *; simp [h,g]

theorem bounds (k : Fin 3) (i : Nat) (h : i < (cand24 k).length) :
    ( ((cand24 k)[i]?.getD 0) < 2^(if k=0 then 20 else 19) → i < first k ) ∧
    ( ((cand24 k)[i]?.getD 0) < 2^20 → i < second k ) ∧ i < 320 := by
  have aux : (List.range (cand24 k).length).all (fun i => decide (
    ( ((cand24 k)[i]?.getD 0) < 2^(if k=0 then 20 else 19) → i < first k ) ∧
    ( ((cand24 k)[i]?.getD 0) < 2^20 → i < second k ) ∧ i < 320)) = true := by
    fin_cases k <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp aux i (List.mem_range.mpr h))

theorem complete (k : Fin 3) (s : Finset Nat) (hs : s.card = 12)
    (h : ∀ i ∈ s, i < (cand24 k).length)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → let a := ((cand24 k)[i]?.getD 0) &&& ((cand24 k)[j]?.getD 0); a &&& (a-1) = 0)
    (hc : (s.filter (fun i => 2^(if k=0 then 20 else 19) ≤ ((cand24 k)[i]?.getD 0))).card ≤ (if k=0 then 5 else 8))
    (hd : (s.filter (fun i => 2^20 ≤ ((cand24 k)[i]?.getD 0))).card ≤ (if k=0 then 5 else 4))
    (ok : check k (List.range (first k))) : (∑ i ∈ s, 2^i) ∈ sols24 k := by
  have hadj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((lit24 k >>> (i*320)) &&& (2^320-1)).testBit j := by
    rw [← packed_eq_lit]
    exact fun i hi j hj hn => adj24 k i j (h i hi) (h j hj) (he i hi j hj hn)
  have ne : s.Nonempty := card_pos.mp (by omega)
  let i := s.min' ne
  have hi : i ∈ s := min'_mem _ _
  have lt : i < first k := by
    by_contra! hn
    have co : s ⊆ s.filter (fun j => 2^(if k=0 then 20 else 19) ≤ ((cand24 k)[j]?.getD 0)) := by
      intro j hj
      refine mem_filter.mpr ⟨hj,not_lt.mp fun hj' => ?_⟩
      exact (not_lt.mpr (hn.trans (min'_le s j hj))) ((bounds k j (h j hj)).1 hj')
    have := card_le_card co
    have : (if k=0 then 5 else 8 : Nat) ≤ 8 := by split <;> decide
    have := le_trans (le_trans (card_le_card co) hc) this
    omega
  have runok := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  rw [← add_sum_erase _ _ hi]
  refine sound _ _ _ _ _ ?_ ?_ ?_ (le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) hc)
    (le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) hd) ?_ ?_ runok
  · intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hij : ¬ j < i+1 := by have : i ≤ j := min'_le s _ hj; omega
    rw [Nat.testBit_and,hadj i hi j hj hne.symm]
    simp [Nat.testBit_xor,hij,(bounds k j (h j hj)).2.2]
  · intro j hj hlt
    simpa using (bounds k j (h j (mem_of_mem_erase hj))).1 (not_le.mp hlt)
  · intro j hj hlt
    simpa using (bounds k j (h j (mem_of_mem_erase hj))).2.1 (not_le.mp hlt)
  · rw [card_erase_of_mem hi,hs]
  · exact fun j hj q hq => hadj j (mem_of_mem_erase hj) q (mem_of_mem_erase hq)
end Rook.Search
#print axioms Rook.Search.complete
