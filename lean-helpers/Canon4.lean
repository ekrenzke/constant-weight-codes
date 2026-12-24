import Assemble4
import Extract4
import Parts4
import OA4
import Last4

namespace Rook
open CWBounds Finset SmallLeave

/-- Every saturated link with four low neighbours is a relabeling of model4. -/
theorem canon4 {C : Code} {x : Y} (hc : IsCode 23 8 6 C) (a : deg C {x} = 21)
    (hk : (L C x).card = 4) :
    ∃ e : Equiv.Perm Y, e 22 = x ∧ ∀ w ∈ model4, insert x (w.map e.toEmbedding) ∈ C := by
  obtain ⟨P, hx, hp⟩ := extract4 hc a hk
  obtain ⟨Q⟩ := proto4 P
  obtain ⟨F⟩ := frame4 P Q
  obtain ⟨e, he, hm⟩ := assemble4 F F.last x hx
  exact ⟨e, he, fun w hw => hp _ (hm w hw)⟩

end Rook
#print axioms Rook.canon4
