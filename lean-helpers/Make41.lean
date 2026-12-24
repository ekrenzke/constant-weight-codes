import Stats41
import Base41
open Finset
namespace P41.Design
variable (P : Design)

theorem disjoint_high {x i j} (hi : (P.T i).card = 6) (hj : (P.T j).card = 6)
    (hxi : x ∈ P.T i) (hxj : x ∈ P.T j) : i = j := by
  by_contra h
  have he := (P.through i hi x hxi).2
  have h1 := single_le_sum (f := P.H) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨h,(P.inc x i).mpr hxi⟩ : i ∈ (P.R x).erase j)
  rw [← add_sum_erase _ _ ((P.inc x j).mpr hxj)] at he
  rw [show P.H j = 1 by simp [H,hj]] at he
  rw [show P.H i = 1 by simp [H,hi]] at h1
  omega

theorem intersect {i x y} (hi : (P.T i).card = 6) (hx : x ∈ P.T i) (hne : x ≠ y) :
    (P.R x ∩ P.R y).card = 1 := by
  have hl := P.lin x y hne
  by_contra hn
  have hd : Disjoint (P.R x) (P.R y) := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have h := P.local_bound x (univ.erase y) (by simp [hne]) (by simpa using hd)
  rw [(P.through i hi x hx).1,(P.through i hi x hx).2] at h
  simp [Row] at h

theorem heavy (i) (hi : (P.T i).card = 6) : Nonempty TD := by
  let A := univ.filter fun j => (P.T j).card = 6
  have ha : A.card = 4 := by
    have hl := sum_le_sum (s := P.T i) (fun x hx => (P.through i hi x hx).1.ge)
    rw [P.weighted,sum_const,hi,smul_eq_mul] at hl
    have h (j) : (P.T i ∩ P.T j).card * P.D j ≤ P.D j := by
      by_cases he : i = j
      · subst j; simp [D,hi]
      · simpa using Nat.mul_le_mul_right (P.D j) (P.dualLin i j he)
    have he := hl.trans (sum_le_sum (fun j _ => h j))
    rw [P.total] at he
    have := P.global_bound
    change (univ.filter _).card = 4
    rw [card_filter]
    change ∑ i, P.H i = 4
    omega
  let e : Fin 4 ≃ A := (Fintype.equivFinOfCardEq (by simpa using ha)).symm
  let I := fun a => (e a).val
  have hi' a : (P.T (I a)).card = 6 := (mem_filter.mp (e a).property).2
  let f : ∀ a, Fin 6 ≃ P.T (I a) := fun a => (Fintype.equivFinOfCardEq (by simpa using hi' a)).symm
  let X := fun a b => (f a b).val
  have hx a b : X a b ∈ P.T (I a) := (f a b).property
  have hm a b : I a ∈ P.R (X a b) := (P.inc _ _).mpr (hx a b)
  refine ⟨⟨fun a b => (P.R (X a b)).erase (I a),?_,?_,?_⟩⟩
  · intro a b
    rw [card_erase_of_mem (hm a b),P.row]
  · intro a b c hbc
    have hne : X a b ≠ X a c := fun h => hbc ((f a).injective (Subtype.ext h))
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    exact (mem_erase.mp h1).1 (card_le_one.mp (P.lin _ _ hne) _
      (mem_inter.mpr ⟨(mem_erase.mp h1).2,(mem_erase.mp h2).2⟩) _ (mem_inter.mpr ⟨hm a b,hm a c⟩))
  · intro a b j k hab
    have hne : I a ≠ I b := fun h => hab (e.injective (Subtype.ext h))
    have h1 : I b ∉ P.R (X a j) := fun h => hne (P.disjoint_high (hi' a) (hi' b) (hx a j) ((P.inc _ _).mp h))
    have h2 : I a ∉ P.R (X b k) := fun h => hne (P.disjoint_high (hi' a) (hi' b) ((P.inc _ _).mp h) (hx b k))
    have hxy : X a j ≠ X b k := fun h => h1 (h.symm ▸ hm b k)
    rw [show (P.R (X a j)).erase (I a) ∩ (P.R (X b k)).erase (I b) = P.R (X a j) ∩ P.R (X b k) by
      ext z
      simp only [mem_inter,mem_erase]
      constructor
      · exact fun h => ⟨h.1.2,h.2.2⟩
      · rintro ⟨hz,hz'⟩
        exact ⟨⟨fun h => h2 (h ▸ hz'),hz⟩,⟨fun h => h1 (h ▸ hz),hz'⟩⟩]
    exact P.intersect (hi' a) (hx a j) hxy

theorem light (ub : CWBounds.UpperBound 29 8 5 38) (h : ∀ i, (P.T i).card ≠ 6) : False := by
  let A := univ.filter fun j => (P.T j).card = 5
  have ha : 39 ≤ A.card := by
    have ht := P.total
    simp [H,h] at ht
    have hw (j) : 1 ≤ (if (P.T j).card = 5 then 1 else 0) + P.D j := by
      have := h j
      have := P.col j
      unfold D; split <;> omega
    have hl := sum_le_sum (s := univ) (fun j _ => hw j)
    rw [sum_add_distrib, ht, ← card_filter] at hl
    simpa [A,Pt] using hl
  have he (i) (hi : i ∈ A) : (P.T i).card = 5 := (mem_filter.mp hi).2
  have hc : CWBounds.IsCode 29 8 5 (A.image P.T) := by
    constructor
    · intro t ht; obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact he i hi
    intro s hs t ht hst
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hu := P.dualLin i j (fun h => hst (h ▸ rfl))
    rw [card_union_of_disjoint (by simp [disjoint_left]; tauto),card_sdiff,card_sdiff,he i hi,he j hj]
    rw [inter_comm (P.T j)]
    omega
  have hin : Set.InjOn P.T (↑A : Set Pt) := by
    intro i hi j _ hij
    by_contra hne
    have e := P.dualLin i j hne
    rw [← hij,inter_self,he i hi] at e
    omega
  have hu := ub _ hc
  rw [card_image_of_injOn hin] at hu
  omega
end P41.Design
