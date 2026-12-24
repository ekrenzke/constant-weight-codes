import Extract29
import Budget29
import Layout29
open Finset CWBounds
namespace K8
set_option maxHeartbeats 800000

theorem graph24 {C : Fam} (h : IsCode 29 12 8 C) (hc : C.card = 24) :
    ∃ S T : Finset Graph, S.card = 12 ∧ T.card = 8 ∧ T ⊆ S ∧
    (∀ a ∈ S, good a) ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 2) ∧
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card = 2) ∧
    (∑ i ∈ S, ∑ j ∈ S, if i = j ∨ (i ∩ j).card = 2 then 0 else 1 : Nat) ≤ 8 := by
  obtain ⟨x,hx,hf,hd⟩ := budget24 h hc
  obtain ⟨S,T,sc,ts,cs,ct,hs,ht,b⟩ := extract24 h hc hx hf hd
  obtain ⟨f,g,q⟩ := layout24 h hx
  have meet (u : Word) (hu : u ∈ S) (v : Word) (hv : v ∈ S) :
      (f u ∩ f v).card = (u ∩ v).card := q u (sc hu) (hs u hu).1 v (sc hv) (hs v hv).1
  have le (u : Word) (hu : u ∈ S) (v : Word) (hv : v ∈ S) (ne : u ≠ v) :
      (u ∩ v).card ≤ 2 := by
    have z := dot_le h u (sc hu) v (sc hv)
    simp [cap,ne,dot] at z
    exact_mod_cast z
  have i : Set.InjOn f ↑S := by
    intro u hu v hv e
    by_contra n
    have m := meet u hu v hv
    rw [← e, meet u hu u hu, inter_self,h.1 u (sc hu)] at m
    have := le u hu v hv n
    omega
  refine ⟨S.image f,T.image f,(card_image_of_injOn i).trans cs,
    (card_image_of_injOn (i.mono (show (↑T : Set Word) ⊆ ↑S from ts))).trans ct,
    image_mono f ts,?_,?_,?_,?_⟩
  · simp only [forall_mem_image]
    exact fun u hu => g u (sc hu) (hs u hu).1 (hs u hu).2
  · simp only [forall_mem_image]
    intro u hu v hv n
    rw [meet u hu v hv]
    exact le u hu v hv (fun e => n (congrArg f e))
  · simp only [forall_mem_image]
    intro u hu v hv n
    rw [meet u (ts hu) v (ts hv)]
    have z := ht u hu v hv
    have ne : u ≠ v := fun e => n (congrArg f e)
    simp [D,cap,dot,ne] at z
    omega
  · simp only [sum_image i]
    suffices z : ((∑ u ∈ S, ∑ v ∈ S, if f u = f v ∨ (f u ∩ f v).card = 2 then 0 else 1 : Nat) : ℤ) ≤ 8 by omega
    push_cast
    refine le_trans (sum_le_sum fun u hu => sum_le_sum fun v hv => ?_) b
    rw [meet u hu v hv]
    by_cases n : u = v
    · subst v; simp [D,cap,dot,h.1 u (sc hu)]
    have := le u hu v hv n
    simp only [D,dot,cap,if_neg n]
    split <;> omega
end K8
