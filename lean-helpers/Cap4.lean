import Arc4
import ArcLP23
open CWBounds Finset Function SmallLeave
namespace Rook
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000

def bits4 (t : ℕ) : Word := univ.filter (fun i => t.testBit i.val)
def degMax (r : ℕ) : ℕ := if r = 1 then 21 else if r = 2 then 5 else if r = 3 then 1 else 78
def lpCap4 (s t : ℕ) := degMax (bits4 t).card - deg model4 (bits4 t) - if t &&& s = t then 1 else 0

def reps4 : List ℕ := [3145743,2363405,3670029,2363909,3409925,3409953,3424769,4063233]
lemma bits4_mask (w : Word) : bits4 (mask w) = w := by ext; simp [bits4, bit_mask]
lemma bits4_sub {t : ℕ} {w : Word} (h : t &&& mask w = t) : bits4 t ⊆ w := by
  intro x hx
  have a : t.testBit x.val = true := (mem_filter.mp hx).2
  rw [← h,Nat.testBit_and] at a
  exact (bit_mask _ _).mp (Bool.and_eq_true _ _ |>.mp a).2

lemma degMax_le {C : Code} (hc : IsCode 23 8 6 C) (q : C.card = 78) (v : Word) :
    deg C v ≤ degMax v.card := by
  have t : Cap C 3 1 := pack hc (by decide)
  unfold degMax
  split
  · next h => obtain ⟨x,rfl⟩ := card_eq_one.mp h; exact cap1 hc x
  split
  · exact step (h:=2) hc t (by decide) v (by assumption)
  split
  · exact t v (by assumption)
  · exact (card_filter_le ..).trans_eq q

end Rook
