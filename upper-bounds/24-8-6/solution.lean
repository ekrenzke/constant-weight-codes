import Cycle86
import Reduce85
import Norm24
import Reindex85
import Iso24
import Dual85
import DFS24
open Finset Rook

theorem solution : CWBounds.UpperBound 24 8 6 84 := by
  intro C hc
  by_contra! h
  obtain ⟨L,E,p,a⟩ := reduce85 C hc (by omega) CyclicLink.cap22_85
  obtain ⟨k,hk⟩ := lay24 p
  obtain ⟨L',E',p',a',hg⟩ := reindex85 p a hk
  obtain ⟨j,hj⟩ := dfs24 p' k hg
  obtain ⟨M,F,q,b,hm⟩ := reindex85 p' a' hj
  have size : (model24 j).card = 22 := by fin_cases j <;> decide +kernel
  have eq : model24 j = M := eq_of_subset_of_card_le hm (by rw [q.card, size])
  subst M
  exact forbid85 j b

#print axioms solution
