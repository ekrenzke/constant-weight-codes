import Tree024
import Tree124
import Tree224
import Clique24
import Iso24
namespace Rook
open Search

theorem dfs24 {L : Code} (p : Pack24 L) (k : Fin 3) (h : grid24 k ⊆ L) : ∃ j : Fin 5, Rel24 L (model24 j) := by
  obtain ⟨s,hs,eq,hi,he,hc,hd⟩ := clique24 p k h
  refine iso24 p k h s hs eq (Search.complete k s hs hi he hc hd ?_)
  fin_cases k
  · exact tree0
  · exact tree1
  · exact tree2
#print axioms dfs24
end Rook
