import Cand24
open Finset SmallLeave
namespace Rook
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private lemma lowMeet (u v : Word) (h : #(u ∩ v) ≤ 1) :
    (mask u &&& mask v) &&& ((mask u &&& mask v)-1) = 0 := by
  have e : mask u &&& mask v = mask (u ∩ v) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,mask_iff,mem_inter]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,y,hy,e⟩
      exact ⟨x,⟨hx,(Fin.ext e : y = x) ▸ hy⟩,rfl⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨_,hx,rfl⟩,_,hy,rfl⟩
  rw [e]
  rcases Nat.eq_zero_or_pos #(u ∩ v) with hz|hz
  · simp [card_eq_zero.mp hz, mask]
  obtain ⟨x,hx⟩ := card_eq_one.mp (show #(u ∩ v) = 1 by omega)
  rw [hx]
  simp only [mask,sum_singleton]
  apply Nat.eq_of_testBit_eq; intro i
  simp

private lemma grid24end (k : Fin 3) :
    deg (grid24 k) {20} = (if k=0 then 0 else 1) ∧
    deg (grid24 k) {19} = (if k=0 then 2 else 1) := by
  fin_cases k <;> decide +kernel

variable {L : Code} (p : Pack24 L) (k : Fin 3) (h : grid24 k ⊆ L)
include p h
private lemma excess (x : Y) :
    #((L \ grid24 k).filter (fun a => x ∈ a)) + deg (grid24 k) {x} ≤ 5 := by
  apply le_trans _ (p.high x)
  unfold deg
  simp only [singleton_subset_iff]
  have heq : ((L \ grid24 k).filter (fun a => x ∈ a)) = (L.filter (fun a => x ∈ a)) \ ((grid24 k).filter (fun a => x ∈ a)) := by
    ext; simp; tauto
  rw [heq,card_sdiff_of_subset (filter_subset_filter _ h)]
  exact (Nat.sub_add_cancel (card_le_card (filter_subset_filter _ h))).le

private lemma tail20 :
    #((L \ grid24 k).filter (fun a => 2^20 ≤ mask a)) ≤ (if k=0 then 5 else 4) := by
  have hs : ((L \ grid24 k).filter (fun a => 2^20 ≤ mask a)) ⊆
      ((L \ grid24 k).filter (fun a => (20 : Y) ∈ a)) := by
    intro w hw
    obtain ⟨hw,le⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨hw, ?_⟩
    by_contra hn
    apply not_lt_of_ge le (mask_aux w 20 ?_).1
    intro x hx
    have hlt := cand24_lt p k h w hw x hx
    have hne : x.val ≠ 20 := fun e => hn ((Fin.ext e : x = 20) ▸ hx)
    omega
  apply le_trans (card_le_card hs)
  have e := excess p k h 20
  rw [(grid24end k).1] at e
  split <;> split at e <;> omega

private lemma tail19 (hne : k ≠ 0) :
    #((L \ grid24 k).filter (fun a => 2^19 ≤ mask a)) ≤ 8 := by
  have hs : ((L \ grid24 k).filter (fun a => 2^19 ≤ mask a)) ⊆
      ((L \ grid24 k).filter (fun a => (20 : Y) ∈ a)) ∪
      ((L \ grid24 k).filter (fun a => (19 : Y) ∈ a)) := by
    intro w hw
    obtain ⟨hw,le⟩ := mem_filter.mp hw
    simp only [mem_union,mem_filter,hw,true_and]
    by_contra! hn
    apply not_lt_of_ge le (mask_aux w 19 ?_).1
    intro x hx
    have hlt := cand24_lt p k h w hw x hx
    have hne : x.val ≠ 20 := fun e => hn.1 ((Fin.ext e : x = 20) ▸ hx)
    have hne' : x.val ≠ 19 := fun e => hn.2 ((Fin.ext e : x = 19) ▸ hx)
    omega
  apply le_trans ((card_le_card hs).trans (card_union_le _ _))
  have e := excess p k h 20
  have f := excess p k h 19
  rw [(grid24end k).1, ite_eq_right hne] at e
  rw [(grid24end k).2, ite_eq_right hne] at f
  omega
theorem clique24 : ∃ s : Finset Nat, s.card = 12 ∧
    L \ grid24 k = s.image (fun i => unmask ((cand24 k)[i]?.getD 0)) ∧
    (∀ i ∈ s, i < (cand24 k).length) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → let a := ((cand24 k)[i]?.getD 0) &&& ((cand24 k)[j]?.getD 0); a &&& (a-1) = 0) ∧
    (s.filter (fun i => 2^(if k=0 then 20 else 19) ≤ ((cand24 k)[i]?.getD 0))).card ≤ (if k=0 then 5 else 8) ∧
    (s.filter (fun i => 2^20 ≤ ((cand24 k)[i]?.getD 0))).card ≤ (if k=0 then 5 else 4) := by
  have ha : ∀ w ∈ L \ grid24 k, ∃ i : ℕ, i < (cand24 k).length ∧
      ((cand24 k)[i]?.getD 0) = mask w := by
    intro w hw
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem (mem_cand24 p k h w hw)
    exact ⟨i,hi,by rw [List.getElem?_eq_getElem hi,eq]; rfl⟩
  choose! f hf he using ha
  have inj : Set.InjOn f ↑(L \ grid24 k) := by
    intro u hu v hv eq
    have e := he u hu
    rw [eq,he v hv] at e
    simpa [unmask_mask] using congrArg unmask e.symm
  have filterBound (n : ℕ) :
      #(((L \ grid24 k).image f).filter (fun i => 2^n ≤ ((cand24 k)[i]?.getD 0))) ≤
      #((L \ grid24 k).filter (fun a => 2^n ≤ mask a)) := by
    rw [filter_image]
    apply le_trans card_image_le
    apply card_le_card
    intro w hw
    obtain ⟨hw,a⟩ := mem_filter.mp hw
    rw [he w hw] at a
    exact mem_filter.mpr ⟨hw,a⟩
  refine ⟨(L \ grid24 k).image f, ?_, ?_, ?_, ?_, ?_, (filterBound _).trans (tail20 p k h)⟩
  · rw [card_image_of_injOn inj, card_sdiff_of_subset h,p.card,grid24_card]
  · rw [image_image]
    exact (image_congr (g:=id) (s:=L \ grid24 k) (fun w hw => by
      simp only [Function.comp_apply, he w hw, unmask_mask, id_eq])).trans image_id |>.symm
  · intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    exact hf w hw
  · intro i hi j hj hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    rw [he u hu, he v hv]
    exact lowMeet u v (p.sep u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 (fun e => hne (congrArg f e)))
  · apply le_trans (filterBound _)
    by_cases ht : k = 0
    · simpa only [ht, ↓reduceIte] using tail20 p k h
    · simpa only [ht, ↓reduceIte] using tail19 p k h ht
#print axioms clique24
end Rook
