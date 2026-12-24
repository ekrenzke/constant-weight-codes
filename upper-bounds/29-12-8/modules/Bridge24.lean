import Kill24
import Graph24
import Adj29
import First24
import Min24
open Finset CWBounds
namespace K8
set_option maxHeartbeats 1800000

theorem bridge24 {C : Fam} (h : IsCode 29 12 8 C) (hc : C.card = 24)
    (order : ∀ {a b : Graph}, good a → good b → plain a ≤ plain b → num a ≤ num b) :
    ∃ (a b : Graph) (S T : Finset Nat),
    good a ∧ good b ∧ (a ∩ b).card = 2 ∧
    (plain a = 6402816 ∨ plain a = 6466304 ∨ plain a = 6480388) ∧
    (∀ p : Equiv.Perm V, plain a ≤ plain (b.image (swapE p))) ∧
    (∀ p : Equiv.Perm V, a.image (swapE p) = a → plain b ≤ plain (b.image (swapE p))) ∧
    (∀ p : Equiv.Perm V, b.image (swapE p) = a → plain b ≤ plain (a.image (swapE p))) ∧
    S.card = 12 ∧ T.card = 8 ∧ T ⊆ S ∧ num a ∈ T ∧ num b ∈ T ∧ num a ≠ num b ∧
    (∀ i ∈ T, i ≠ num a → num b ≤ i) ∧
    (∀ l : List Nat, ∀ i ∈ T, i ≠ num a → i ≠ num b → (Cut.allowed (num a) (num b) l).testBit i = true) ∧
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → (adjE i).testBit j = true) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (adjC i).testBit j = true) ∧
    (∑ i ∈ S, ∑ j ∈ S, if i = j ∨ (adjE i).testBit j = true then 0 else 1 : Nat) ≤ 8 := by
  obtain ⟨S,T,s,t,sub,g,c,e,z⟩ := graph24 h hc
  obtain ⟨U,W,a,b,u,w,l,G,r,q,ha,hb,n,m,p,bud⟩ := minimize24 s t sub g c e z
  have A := G a (l ha)
  have B := G b (l hb)
  have inj : Set.InjOn num ↑U := fun i hi j hj => num_inj (G i hi) (G j hj)
  refine ⟨a,b,U.image num,W.image num,A,B,q a ha b hb n,first24 A (m a ha),
    m b hb,p a ha b hb n,p b hb a ha n.symm,(card_image_of_injOn inj).trans u,
    (card_image_of_injOn (inj.mono (show (↑W : Set Graph) ⊆ ↑U from l))).trans w,
    image_mono num l,mem_image_of_mem _ ha,mem_image_of_mem _ hb,
    fun e => n (num_inj A B e),?_,?_,?_,?_,?_⟩
  · simp only [forall_mem_image]
    intro i hi ne
    have iden (t : Graph) : t.image (swapE (Equiv.refl V)) = t := by
      have g : swapE (Equiv.refl V) = id := by decide +kernel
      rw [g,image_id]
    apply order B (G i (l hi))
    have z := p a ha i hi (fun e => ne (congrArg num e.symm)) (Equiv.refl V) (iden a)
    rwa [iden] at z
  · intro l0
    simp only [forall_mem_image]
    intro i hi xa xb
    exact Cut.keeps A B (G i (l hi)) ha hb hi (fun e => xa (congrArg num e)) (fun e => xb (congrArg num e)) m p l0
  · simp only [forall_mem_image]
    intro i hi j hj ne
    exact (adjE_bit (G i (l hi)) (G j (l hj))).mpr (q i hi j hj fun e => ne (congrArg num e))
  · simp only [forall_mem_image]
    intro i hi j hj ne
    exact (adjC_bit (G i hi) (G j hj)).mpr (r i hi j hj fun e => ne (congrArg num e))
  · simp only [sum_image inj]
    refine le_trans (sum_le_sum fun i hi => sum_le_sum fun j hj => ?_) bud
    simp only [adjE_bit (G i hi) (G j hj),show num i = num j ↔ i = j from
      ⟨num_inj (G i hi) (G j hj),congrArg num⟩,le_refl]
end K8
