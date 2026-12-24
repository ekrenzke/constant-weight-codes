import Mathlib

/-! Normalization of the five forbidden symbols, possibly with one twin. -/
namespace Cap31
open Finset

def X (b : Bool) (i : Fin 5) : Fin 7 := if b && i == 0 then 1 else Fin.castLE (by decide) i

private theorem relabel (x : Fin 5 → Fin 7) (hx : 4 ≤ #(univ.image x)) :
    ∃ (b : Bool) (σ : Equiv.Perm (Fin 5)) (τ : Equiv.Perm (Fin 7)), ∀ i, τ (x (σ i)) = X b i := by
  by_cases hi : Function.Injective x
  · obtain ⟨τ, h⟩ := Equiv.Perm.exists_extending_pair x (X false) hi (by decide)
    exact ⟨false, Equiv.refl _, τ, h⟩
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i,j,hij,hn⟩ := hi
  obtain ⟨σ, he⟩ := Equiv.Perm.exists_extending_pair
    (fun k : Fin 2 => if k = 0 then (0 : Fin 5) else 1) (fun k => if k = 0 then i else j)
    (by decide) (by intro p q; fin_cases p <;> fin_cases q <;> simp [hn,Ne.symm hn])
  let y := fun k => x (σ k)
  have hy : y 0 = y 1 := by
    have h0 : σ 0 = i := he 0
    have h1 : σ 1 = j := he 1
    simp only [y,h0,h1,hij]
  let T := (univ : Finset (Fin 5)).erase 0
  have hit : univ.image x ⊆ T.image y := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    obtain ⟨w,rfl⟩ := σ.surjective u
    by_cases hw : w = 0
    · subst w; exact mem_image.mpr ⟨1, by decide, hy.symm⟩
    exact mem_image.mpr ⟨w, mem_erase.mpr ⟨hw, mem_univ _⟩,rfl⟩
  have hyi : Set.InjOn y ↑T := card_image_iff.mp (le_antisymm card_image_le
    (le_trans (show T.card ≤ 4 by decide) (hx.trans (card_le_card hit))))
  obtain ⟨τ,h⟩ := Equiv.Perm.exists_extending_pair
    (fun k : T => y k) (fun k => X true k) (by
      intro p q e
      exact Subtype.ext (hyi p.property q.property e)) (by decide)
  refine ⟨true,σ,τ,?_⟩
  intro k
  by_cases hk : k = 0
  · subst k
    change τ (y 0) = X true 1
    rw [hy]; exact h ⟨1,by decide⟩
  exact h ⟨k,mem_erase.mpr ⟨hk,mem_univ _⟩⟩

theorem twin (x : Fin 5 → Fin 7) (hx : 4 ≤ #(univ.image x))
    (f : Fin 30 → Fin 5 → Fin 7) (hi : ∀ z, Function.Injective (f z))
    (hd : ∀ z i, f z i ≠ x i) (hs : ∀ z i j, f z i = x j → f z j ≠ x i)
    (hp : ∀ z w i j, z ≠ w → f z i = f w i → f z j = f w j → i = j) :
    ∃ (b : Bool) (f : Fin 30 → Fin 5 → Fin 7), (∀ z, Function.Injective (f z)) ∧
      (∀ z i, f z i ≠ X b i) ∧ (∀ z i j, f z i = X b j → f z j ≠ X b i) ∧
      (∀ z w i j, z ≠ w → f z i = f w i → f z j = f w j → i = j) := by
  obtain ⟨b,σ,τ,h⟩ := relabel x hx
  refine ⟨b, fun z i => τ (f z (σ i)), fun z => τ.injective.comp ((hi z).comp σ.injective), ?_, ?_, ?_⟩
  · intro z i
    rw [← h]; exact fun e => hd z _ (τ.injective e)
  · intro z i j
    rw [← h, ← h]; exact fun e e' => hs z _ _ (τ.injective e) (τ.injective e')
  exact fun z w i j e u v => σ.injective (hp z w _ _ e (τ.injective u) (τ.injective v))

#print axioms twin
end Cap31
