import Reduce33
import MakeDual33
import NormDual33
import BitsDual33
import Six33
import DualSound33
import DualCover33

open P33

theorem solution : CWBounds.UpperBound 33 10 6 31 := by
  apply P33.reduce
  intro P
  obtain ⟨D⟩ := dualOf P
  obtain ⟨k,E,h⟩ := normDual D
  by_cases hk : k = 0
  · subst k; exact sixFalse E h
  obtain ⟨X,Y,sx,sz,_,hb,leadX,bound,_,cl,cp,pl⟩ := bitsDual E k h
  have he : k = 1 ∨ k = 2 := by omega
  exact Z.noDual k (fun i => Z.all_cover k i he) X Y sx sz leadX bound cl cp pl

#print axioms solution
