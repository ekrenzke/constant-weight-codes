import Two29
open Finset
namespace K8
set_option maxHeartbeats 800000

private structure Config24 (S T : Finset Graph) : Prop where
  hs : S.card = 12
  ht : T.card = 8
  sub : T ⊆ S
  hg : ∀ a ∈ S, good a
  hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 2
  he : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card = 2
  hb : (∑ i ∈ S, ∑ j ∈ S, if i = j ∨ (i ∩ j).card = 2 then 0 else 1 : Nat) ≤ 8

private def ren24 (p : Equiv.Perm V) (s : Graph) := s.image (swapE p)
private theorem relabel24 {S T : Finset Graph} (h : Config24 S T) (p : Equiv.Perm V) :
    Config24 (S.image (ren24 p)) (T.image (ren24 p)) ∧ Function.Injective (ren24 p) := by
  have hend (e : E) : ends (swapE p e) = (ends e).image p := by
    rw [swapE, ends_id _ _ (p.injective.ne (ends_ne e)),ends,image_insert,image_singleton]
  have hin : Function.Injective (swapE p) := by
    intro a b he
    apply ends_inj
    apply image_injective p.injective
    rw [← hend,← hend,he]
  have hi : Function.Injective (ren24 p) := image_injective hin
  have inter (a b : Graph) : (ren24 p a ∩ ren24 p b).card = (a ∩ b).card := by
    rw [ren24,ren24,← image_inter _ _ hin,card_image_of_injective _ hin]
  refine ⟨⟨by rw [card_image_of_injective _ hi]; exact h.hs,
    by rw [card_image_of_injective _ hi]; exact h.ht,image_mono _ h.sub,?_,?_,?_,?_⟩,hi⟩
  · intro a ha i
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    have e : ren24 p s ∩ through i = ren24 p (s ∩ through (p.symm i)) := by
      ext x
      simp only [ren24,through,mem_inter,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨⟨j,hj,rfl⟩,he⟩
        rw [hend] at he
        obtain ⟨k,hk,rfl⟩ := mem_image.mp he
        exact ⟨j,⟨hj,by simpa using hk⟩,rfl⟩
      · rintro ⟨j,⟨hj,hk⟩,rfl⟩
        exact ⟨⟨j,hj,rfl⟩,by rw [hend]; exact mem_image.mpr ⟨_,hk,p.apply_symm_apply i⟩⟩
    rw [e,ren24,card_image_of_injective _ hin]
    exact h.hg s hs _
  · intro a ha b hb hab
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    rw [inter]
    exact h.hc _ hs _ ht (fun e => hab (congrArg _ e))
  · intro a ha b hb hab
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    rw [inter]
    exact h.he _ hs _ ht (fun e => hab (congrArg _ e))
  · rw [sum_image hi.injOn]
    simp_rw [sum_image hi.injOn,inter,hi.eq_iff]
    exact h.hb

theorem minimize24 {S T : Finset Graph} (hs : S.card = 12) (ht : T.card = 8) (hst : T ⊆ S)
    (hg : ∀ a ∈ S, good a) (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 2)
    (he : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card = 2)
    (hbudget : (∑ i ∈ S, ∑ j ∈ S, if i = j ∨ (i ∩ j).card = 2 then 0 else 1 : Nat) ≤ 8) :
   ∃ (U W : Finset Graph) (a b : Graph), U.card = 12 ∧ W.card = 8 ∧ W ⊆ U ∧
    (∀ a ∈ U, good a) ∧ (∀ a ∈ U, ∀ b ∈ U, a ≠ b → (a ∩ b).card ≤ 2) ∧
    (∀ a ∈ W, ∀ b ∈ W, a ≠ b → (a ∩ b).card = 2) ∧ a ∈ W ∧ b ∈ W ∧ a ≠ b ∧
    (∀ c ∈ W, ∀ p : Equiv.Perm V, plain a ≤ plain (c.image (swapE p))) ∧
    (∀ c ∈ W, ∀ d ∈ W, c ≠ d → ∀ p : Equiv.Perm V, c.image (swapE p) = a → plain b ≤ plain (d.image (swapE p))) ∧
    (∑ i ∈ U, ∑ j ∈ U, if i = j ∨ (i ∩ j).card = 2 then 0 else 1 : Nat) ≤ 8 := by
  classical
  let first (n : ℕ) := ∃ U W, Config24 U W ∧ ∃ a ∈ W, plain a = n
  have hf : ∃ n, first n := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨_,S,T,⟨hs,ht,hst,hg,hc,he,hbudget⟩,a,ha,rfl⟩
  let second (n : ℕ) := ∃ U W, Config24 U W ∧ ∃ a ∈ W, plain a = Nat.find hf ∧
    ∃ b ∈ W, a ≠ b ∧ plain b = n
  have hu : ∃ n, second n := by
    obtain ⟨U,W,h,a,ha,e⟩ := Nat.find_spec hf
    have hpos : 0 < (W.erase a).card := by
      rw [card_erase_of_mem ha]
      have := h.ht
      omega
    obtain ⟨b,hb⟩ := card_pos.mp hpos
    obtain ⟨ne,hbw⟩ := mem_erase.mp hb
    exact ⟨_,U,W,h,a,ha,e,b,hbw,ne.symm,rfl⟩
  obtain ⟨U,W,h,a,ha,ea,b,hb,ne,eb⟩ := Nat.find_spec hu
  refine ⟨U,W,a,b,h.hs,h.ht,h.sub,h.hg,h.hc,h.he,ha,hb,ne,?_,?_,h.hb⟩
  · intro c hw p
    rw [ea]
    exact Nat.find_min' hf ⟨_,_,(relabel24 h p).1,_,mem_image_of_mem (ren24 p) hw,rfl⟩
  · intro c hw d hd hcd p hp
    rw [eb]
    obtain ⟨h',hi⟩ := relabel24 h p
    change ren24 p c = a at hp
    exact Nat.find_min' hu ⟨_,_,h',_,mem_image_of_mem (ren24 p) hw,by rw [hp,ea],
      _,mem_image_of_mem (ren24 p) hd,hi.ne hcd,rfl⟩
end K8
#print axioms K8.minimize24
