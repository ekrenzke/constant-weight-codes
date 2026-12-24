import Rook24
import ArcLP23
namespace Rook
open Finset SmallLeave

def bits24 (t : ℕ) : Word := univ.filter (fun x => t.testBit x.val)
def lpCap24 (L : Code) (t : ℕ) :=
  let T := bits24 t
  if T.card = 1 then 22 - deg L T else
  if T.card = 2 then 5 - deg L T else
  if T.card = 3 then 1 else 66

theorem lpSound24 {L C : Code} {arcs : List ℕ} (h : Arc24 L C)
    (ha : ∀ w ∈ C, mask w ∈ arcs) (scale : ℕ) (coeff : List (ℕ × ℕ))
    (chk : lpCheck arcs (lpCap24 L) 65 scale coeff = true) : False := by
  have hcap : ∀ t : ℕ, (C.filter fun w => t &&& mask w = t).card ≤ lpCap24 L t := by
    intro t
    have le : (C.filter fun w => t &&& mask w = t).card ≤ deg C (bits24 t) := by
      apply card_le_card
      intro w hw
      obtain ⟨hw,he⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨hw,?_⟩
      intro x hx
      have b : t.testBit x.val = true := (mem_filter.mp hx).2
      rw [← he,Nat.testBit_and] at b
      exact (bit_mask _ _).mp (Bool.and_eq_true _ _ |>.mp b).2
    refine le.trans ?_
    unfold lpCap24
    generalize bits24 t = T
    dsimp only
    split
    · next hc => obtain ⟨x,rfl⟩ := card_eq_one.mp hc; have := h.one x; omega
    split
    · next hc => obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc; have := h.two x y hxy; omega
    split
    · exact h.three T (by assumption)
    · exact (card_filter_le ..).trans_eq h.card
  have := lpSound ha hcap chk
  rw [h.card] at this
  omega
#print axioms lpSound24
end Rook
