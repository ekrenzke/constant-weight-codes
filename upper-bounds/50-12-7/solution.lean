import Reduce50
import Reindex50
import NoArc50

theorem solution : CWBounds.UpperBound 50 12 7 56 := by
  apply Pack50.reduce
  intro I G _ _ _ _ σ U V W h
  obtain ⟨Z⟩ := h.toArc
  exact Pack50.noArc Z

#print axioms solution
