import NoSeed4
import Canon4
import Close23
open Finset CWBounds Rook SmallLeave

theorem solution : CWBounds.UpperBound 23 8 6 77 := by
  intro C hc
  have u : C.card ≤ 78 := Rook.bound C hc
  by_contra! h
  have q : C.card = 78 := by omega
  apply close3 hc q
  intro x a
  have := (saturated hc a).1
  by_contra! h
  exact noCanon4 hc q (canon4 hc a (by omega))

#print axioms solution
