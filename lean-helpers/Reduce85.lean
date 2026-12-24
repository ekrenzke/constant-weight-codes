import Reduce24
import Arc85
namespace Rook
open Finset SmallLeave CWBounds Split24

private theorem norm85 (C : Family) (hc : IsCode 24 8 6 C) (h : #C = 85) (h1 : Cap C 1 22) :
    ∃ D : Family, IsCode 24 8 6 D ∧ #D = 85 ∧ deg D {0} = 22 := by
  have ex : ∃ i : Fin 24, deg C {i} = 22 := by
    by_contra! neg
    have t := deficit hc h1 (h:=0) (A:=∅) rfl
    rw [show deg C ∅ = #C by simp [deg]] at t
    have b : ∑ _ : Fin 24, 1 ≤ ∑ i : Fin 24, (22 - deg C {i}) := by
      apply sum_le_sum
      intro i _
      have := h1 {i} (by simp)
      specialize neg i
      omega
    simp at b t
    omega
  obtain ⟨i,hi⟩ := ex
  let e := Equiv.swap i (0 : Fin 24)
  let f : W ↪ W := ⟨map e.toEmbedding, map_injective _⟩
  refine ⟨C.map f, ⟨?_,?_⟩, (card_map _).trans h, ?_⟩
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hA
    exact (card_map _).trans (hc.1 a ha)
  · intro A hA B hB ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hB
    have d := hc.2 a ha b hb (fun e => ne (congrArg f e))
    rw [← card_map (f:=e.toEmbedding), map_union, Finset.map_sdiff, Finset.map_sdiff] at d
    exact d
  · unfold deg at *
    rw [filter_map, card_map, ← hi]
    congr 1
    apply filter_congr
    intro A _
    have eq : ({i} : W).map e.toEmbedding = {0} := by simp [e]
    exact eq ▸ (map_subset_map (f := e.toEmbedding) (s₁:={i}) (s₂:=A))

theorem reduce85 (C : Family) (hc : IsCode 24 8 6 C) (h : 85 ≤ #C)
    (cap : ∀ D : Family, IsCode 24 8 6 D → 85 ≤ #D → Cap D 1 22) :
    ∃ L E : Code, Pack24 L ∧ Arc85 L E := by
  obtain ⟨D,hd,q⟩ := exists_subset_card_eq h
  have hd' : IsCode 24 8 6 D := ⟨fun A hA => hc.1 A (hd hA),
    fun A hA B hB => hc.2 A (hd hA) B (hd hB)⟩
  obtain ⟨C,hc,h,ds⟩ := norm85 D hd' q (cap D hd' q.ge)
  have h3 : Cap C 3 1 := pack hc (by decide)
  have h2 : Cap C 2 5 := step hc h3 (by decide)
  have h1 := cap C hc h.ge
  let P := C.filter (0 ∈ ·)
  let Q := C.filter (0 ∉ ·)
  have p (A) (ha : A ∈ P) : A ∈ C ∧ 0 ∈ A := mem_filter.mp ha
  have q (A) (ha : A ∈ Q) : A ∈ C ∧ 0 ∉ A := mem_filter.mp ha
  have pi := inj P (fun A ha B hb => iff_of_true (p A ha).2 (p B hb).2)
  have qi := inj Q (fun A ha B hb => iff_of_false (q A ha).2 (q B hb).2)
  have pc : #P = 22 := by simpa [deg,P] using ds
  have qc : #Q = 63 := by
    have b : #P + #Q = #C := card_filter_add_card_filter_not (s:=C) (0 ∈ ·)
    omega
  have split (S : Word) : deg (P.image down) S + deg (Q.image down) S = deg C (S.image Fin.succ) := by
    rw [degree P pi, degree Q qi]
    unfold deg P Q
    simp only [filter_filter]
    simpa only [filter_filter, and_comm] using
      card_filter_add_card_filter_not (s:=C.filter (S.image Fin.succ ⊆ ·)) (0 ∈ ·)
  refine ⟨P.image down, Q.image down, ⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rw [card_image_iff.mpr pi, pc]
  · intro A hA
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
    rw [Split24.size,card_erase_of_mem (p A ha).2,hc.1 A (p A ha).1]
  · intro A hA B hB e
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hB
    have := CyclicLink.pk hc (p A ha).1 (p B hb).1 (fun f => e (congrArg down f))
    rw [meet,card_erase_of_mem (mem_inter.mpr ⟨(p A ha).2,(p B hb).2⟩)]
    omega
  · intro x
    rw [degree P pi,image_singleton]
    have u := h2 {0,x.succ} (by simp [(Fin.succ_ne_zero x).symm])
    simpa [deg,P,filter_filter,insert_subset_iff] using u
  · rw [card_image_iff.mpr qi, qc]
  · intro A hA
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
    rw [Split24.size,erase_eq_of_notMem (q A ha).2,hc.1 A (q A ha).1]
  · intro A hA B hB
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hB
    have e : A ≠ B := fun f => (q A ha).2 (f.symm ▸ (p B hb).2)
    rw [meet]
    exact (card_le_card (erase_subset _ _)).trans (CyclicLink.pk hc (q A ha).1 (p B hb).1 e)
  · intro x; rw [split,image_singleton]; exact h1 _ (by simp)
  · intro x y e
    rw [split]
    exact h2 _ (by rw [card_image_of_injective _ (Fin.succ_injective 23)]; simp [e])
  · intro S hs
    exact (Nat.le_add_left _ _).trans ((split S).le.trans (h3 _ (by
      rw [card_image_of_injective _ (Fin.succ_injective 23),hs])))
end Rook
#print axioms Rook.reduce85
