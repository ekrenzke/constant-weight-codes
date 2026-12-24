import Base37
import TDPerm41
import MOLS41

namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

/-- The six other lines through each of four full points would give four
    mutually orthogonal parallel classes on the 36 points outside A. -/
theorem notFour (A : Line) (ha : A ∈ P.C) : #(A ∩ P.V) ≤ 3 := by
  by_contra! he
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show 4 ≤ #(A ∩ P.V) by omega)
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  let I := fun a => (e a).val
  have hi a : I a ∈ A := (mem_inter.mp (ht (e a).property)).1
  have hv a : defect P.C (I a) = 0 :=
    (mem_filter.mp (mem_inter.mp (ht (e a).property)).2).2
  let L := fun a => (link P.C (I a)).erase A
  have hl (a) : #(L a) = 6 := by
    have hh : (7:ℤ) - #(link P.C (I a)) = 0 := hv a
    have hA : A ∈ link P.C (I a) := mem_filter.mpr ⟨ha,hi a⟩
    unfold L
    rw [card_erase_of_mem hA]
    omega
  let f : ∀ a, Fin 6 ≃ L a := fun a => (Fintype.equivFinOfCardEq (by simpa using hl a)).symm
  let X := fun a b => (f a b).val
  have hx a b : X a b ∈ P.C := (mem_filter.mp (mem_erase.mp (f a b).property).2).1
  have hm a b : I a ∈ X a b := (mem_filter.mp (mem_erase.mp (f a b).property).2).2
  have hat (a b) {z} (hz : z ∈ X a b) (hz' : z ∈ A) : z = I a :=
    card_le_one.mp (P.pack.p _ (hx a b) _ ha (mem_erase.mp (f a b).property).1) _
      (mem_inter.mpr ⟨hz,hz'⟩) _ (mem_inter.mpr ⟨hm a b,hi a⟩)
  let S := fun a b => (X a b).erase (I a)
  have hs a b : S a b ⊆ Aᶜ := by
    intro z hz
    rw [mem_compl]
    exact fun h => (mem_erase.mp hz).1 (hat a b (mem_erase.mp hz).2 h)
  have hf : Fintype.card (↥Aᶜ) = 36 := by
    rw [Fintype.card_coe, card_compl, P.pack.w _ ha]; rfl
  let u : (↥Aᶜ) ↪ Fin 41 := (Fintype.equivFinOfCardEq hf).toEmbedding.trans (Fin.castLEEmb (by decide))
  let g (x : Pt) : Fin 41 := if h : x ∈ Aᶜ then u ⟨x,h⟩ else 0
  have inj : Set.InjOn g (↑Aᶜ : Set Pt) := by
    intro x hx y hy h
    simp only [g,dite_eq_left (show x ∈ Aᶜ from hx),dite_eq_left (show y ∈ Aᶜ from hy)] at h
    exact congrArg Subtype.val (u.injective h)
  have cap (a i b j) : #((S a i).image g ∩ (S b j).image g) = #(S a i ∩ S b j) := by
    rw [← image_inter_of_injOn (S a i) (S b j) (inj.mono (by
      intro z hz
      exact hz.elim (@hs a i z) (@hs b j z))), card_image_of_injOn]
    exact inj.mono (fun z hz => hs a i (mem_inter.mp hz).1)
  suffices Nonempty P41.TD by
    exact this.some.noTD P41.noMOLS
  refine ⟨⟨fun a i => (S a i).image g,?_,?_,?_⟩⟩
  · intro a b
    rw [card_image_of_injOn (inj.mono (by exact hs a b))]
    unfold S
    rw [card_erase_of_mem (hm a b),P.pack.w _ (hx a b)]
  · intro a b c hbc
    rw [cap]
    have hne : X a b ≠ X a c := fun h => hbc ((f a).injective (Subtype.ext h))
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    exact (mem_erase.mp h1).1 (card_le_one.mp (P.pack.p _ (hx a b) _ (hx a c) hne) _
      (mem_inter.mpr ⟨(mem_erase.mp h1).2,(mem_erase.mp h2).2⟩) _ (mem_inter.mpr ⟨hm a b,hm a c⟩))
  · intro a b j k hab
    rw [cap]
    have hne : I a ≠ I b := fun h => hab (e.injective (Subtype.ext h))
    have h1 : I b ∉ X a j := fun h => hne (hat a j h (hi b)).symm
    have h2 : I a ∉ X b k := fun h => hne (hat b k h (hi a))
    have hxy : X a j ≠ X b k := fun h => h1 (h.symm ▸ hm b k)
    rw [show S a j ∩ S b k = X a j ∩ X b k by
      ext z
      simp only [S,mem_inter,mem_erase]
      constructor
      · exact fun h => ⟨h.1.2,h.2.2⟩
      · rintro ⟨hz,hz'⟩
        exact ⟨⟨fun h => h2 (h ▸ hz'),hz⟩,⟨fun h => h1 (h ▸ hz),hz'⟩⟩]
    apply core_hit P.pack (hx a j) _ hxy
    refine mem_filter.mpr ⟨hx b k,?_⟩
    by_contra hn
    have hh := (low (by rfl) P.pack (mem_filter.mpr ⟨hx b k,hn⟩) (hm b k)).1
    rw [hv] at hh
    omega
end Cap37.State
#print axioms Cap37.State.notFour
