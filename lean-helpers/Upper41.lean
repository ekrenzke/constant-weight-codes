import Make41
import TDPerm41
import MOLS41
import Code29
import Relation29
import Lower29

namespace P41

/-- Use the result proved for 29-8-5. -/
private theorem source : CWBounds.UpperBound 29 8 5 38 := by
  intro C hc
  by_contra! hs
  obtain ⟨D⟩ := P29.designOfCode C hc hs
  exact D.impossible D.relBig

theorem bound : CWBounds.UpperBound 41 12 7 28 := by
  apply reduce
  intro P
  by_cases h : ∀ i, (P.T i).card ≠ 6
  · exact P.light source h
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨D⟩ := P.heavy i hi
  exact D.noTD noMOLS
end P41
