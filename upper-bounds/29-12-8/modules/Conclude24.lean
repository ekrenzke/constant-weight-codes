import Bridge24
import Cert24
import Second24
import Search29
open CWBounds Finset
namespace K8
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def cleared (p : Nat × Nat) := ∃ l, checkPair adjE adjC p.1 p.2 (Cut.allowed p.1 p.2 l) = true

theorem clearAux (x y z : Nat) (h : ∃ l, Cut.allowed x y l = z)
    (e : checkPair adjE adjC x y z = true) : cleared (x,y) := by
  obtain ⟨l,hl⟩ := h
  change ∃ l, checkPair adjE adjC x y (Cut.allowed x y l) = true
  exact ⟨l,hl.symm ▸ e⟩

theorem bound23 (all : ∀ p ∈ pairs24, cleared p) : CWBounds.UpperBound 29 12 8 23 := by
  intro C h
  by_contra! hc
  obtain ⟨R,sub,size⟩ := exists_subset_card_eq (show 24 ≤ C.card from hc)
  have H : IsCode 29 12 8 R := ⟨fun u hu => h.1 u (sub hu),fun u hu v hv => h.2 u (sub hu) v (sub hv)⟩
  obtain ⟨a,b,S,T,A,B,e,r,m,n,o,s,t,l,ha,hb,ne,hm,allow,hE,hC,z⟩ := bridge24 H size num_le
  obtain ⟨w,hw⟩ := all _ (second24 A B e r m n o)
  exact checkPair_sound adjE adjC (num a) (num b) _ S T hw s t l ha hb ne hm (allow w) hE hC z

theorem clearCons {p : Nat × Nat} {l : List (Nat × Nat)} (h : cleared p)
    (t : ∀ q ∈ l, cleared q) : ∀ q ∈ p::l, cleared q := by
  intro q hq; rcases List.mem_cons.mp hq with rfl|e
  · exact h
  · exact t q e
end K8
#print axioms K8.bound23
