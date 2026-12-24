import Code29
import Relation29
import Lower29

theorem solution : CWBounds.UpperBound 29 8 5 38 := by
  intro C hc
  by_contra! hs
  obtain ⟨D⟩ := P29.designOfCode C hc hs
  exact D.impossible D.relBig
