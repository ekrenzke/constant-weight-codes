/- The statement every Lean proof of an upper bound must prove, word for word (not yet built: needs the Mac's Mathlib).
   A word is the set of positions holding a one; the distance of two words is the size of their symmetric difference. -/
import Mathlib

namespace CWBounds

def IsCode (n d w : ℕ) (C : Finset (Finset (Fin n))) : Prop :=
  (∀ x ∈ C, x.card = w) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ ((x \ y) ∪ (y \ x)).card

/-- A(n,d,w) ≤ u. -/
def UpperBound (n d w u : ℕ) : Prop := ∀ C : Finset (Finset (Fin n)), IsCode n d w C → C.card ≤ u

/-- Known-answer check of the plumbing: A(n,d,w) ≤ C(n,w), so A(5,2,2) ≤ 10 (= A(5,2,2)). -/
theorem le_choose (n d w : ℕ) : UpperBound n d w (n.choose w) := by
  intro C ⟨hw, _⟩
  have : C ⊆ (Finset.univ : Finset (Fin n)).powersetCard w := fun x hx =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ x, hw x hx⟩
  simpa using Finset.card_le_card this

end CWBounds
