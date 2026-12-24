import Global18
import Reduce18
import Norm18
import Clique18

theorem solution : CWBounds.UpperBound 18 6 5 71 := by
  intro C h
  by_contra! hn
  obtain ⟨a,b,c,hab,hac,hbc,h20,h5,h5',miss⟩ := global18 C h hn
  obtain ⟨G,hr,hc,red⟩ := Reduce18.reduce h hab hac hbc h20 h5 h5' miss
  obtain ⟨s,f,g,hs,hg⟩ := norm18 G hr hc
  obtain ⟨T,ht,hm,hp⟩ := red s f g hg
  exact clique18 s hs T ht hm hp

#print axioms solution
