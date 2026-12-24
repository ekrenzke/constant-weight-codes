import Two29
open Finset
namespace K8
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
-- First ten transpositions reduce 3507 graphs to five local minima.
-- The last two permutations reduce the two noncanonical 8-vertex factors.
-- cmp is plain modulo 2^28−1; conservatively retain ties and wrapped zeros.
private def ps : List (Equiv.Perm V) := [
  Equiv.swap 7 0, Equiv.swap 6 7, Equiv.swap 5 6, Equiv.swap 4 5, Equiv.swap 3 4,
  Equiv.swap 0 3, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 0 1, Equiv.swap 3 6,
  (((Equiv.swap 2 3).trans (Equiv.swap 2 4)).trans (Equiv.swap 5 6)),
  ((((((Equiv.swap 0 3).trans (Equiv.swap 1 4)).trans (Equiv.swap 2 0)).trans (Equiv.swap 2 1)).trans (Equiv.swap 5 6)).trans (Equiv.swap 5 7))]
private def reduced (m : Nat) := ps.all fun p =>
  Nat.ble (cmp m) (cmp (moved p m)) || Nat.beq (cmp (moved p m)) 0
private theorem only3 : (allG.filter reduced).map cmp = [6480388,6466304,6402816] := by decide +kernel

theorem first24 {a : Graph} (hg : good a) (hm : ∀ p : Equiv.Perm V, plain a ≤ plain (a.image (swapE p))) :
    plain a = 6402816 ∨ plain a = 6466304 ∨ plain a = 6480388 := by
  have h : reduced (bits a) = true := by
    apply List.all_eq_true.mpr
    intro p _
    simp only [moved_eq, cmp_bits, Bool.or_eq_true]
    have h₁ := hm p
    have h₂ := plain_le (a.image (swapE p))
    rcases h₂.eq_or_lt with he|hl
    · right; rw [he,Nat.mod_self]; rfl
    · left; rw [Nat.mod_eq_of_lt (h₁.trans_lt hl),Nat.mod_eq_of_lt hl]; exact Nat.ble_eq.mpr h₁
  have hh := List.mem_map_of_mem (f := cmp) (List.mem_filter.mpr ⟨all_mem hg,h⟩)
  rw [only3,cmp_bits] at hh
  have hle := plain_le a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  omega
end K8
#print axioms K8.first24
