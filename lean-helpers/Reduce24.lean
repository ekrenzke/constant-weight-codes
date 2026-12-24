import Rook24
import Cycle24

/- A code of size ≥88 would have every degree exactly 22. Split it at
   coordinate zero into the link and the arcs, on the same 23 points. -/
namespace Rook
open Finset SmallLeave CWBounds
namespace Split24
abbrev W := Finset (Fin 24)
abbrev Family := Finset W

def down (A : W) : Word := univ.filter fun i => i.succ ∈ A
lemma mem (i : Y) (A : W) : i ∈ down A ↔ i.succ ∈ A := by simp [down]
lemma up (A : W) : (down A).image Fin.succ = A.erase 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [mem]
lemma size (A : W) : #(down A) = #(A.erase 0) := by
  rw [← up, card_image_of_injective _ (Fin.succ_injective 23)]
lemma meet (A B : W) : #(down A ∩ down B) = #((A ∩ B).erase 0) := by
  rw [← size, show down (A ∩ B) = down A ∩ down B by ext; simp [mem]]
lemma inj (T : Family) (h : ∀ A ∈ T, ∀ B ∈ T, 0 ∈ A ↔ 0 ∈ B) :
    Set.InjOn down (T : Set W) := by
  intro A hA B hB e
  ext i
  refine Fin.cases (h A hA B hB) (fun j => ?_) i
  rw [← mem, ← mem, e]
lemma degree (T : Family) (h : Set.InjOn down (T : Set W)) (S : Word) :
    deg (T.image down) S = deg T (S.image Fin.succ) := by
  have eq : (T.image down).filter (S ⊆ ·) =
      (T.filter (S.image Fin.succ ⊆ ·)).image down := by
    rw [filter_image]
    apply congrArg (image down)
    apply filter_congr
    intro A _
    simp [Finset.subset_iff, mem]
  unfold deg
  rw [eq, card_image_iff.mpr (h.mono (filter_subset _ _))]
end Split24
open Split24

set_option maxHeartbeats 800000 in
theorem reduce24 (C : Finset (Finset (Fin 24))) (hc : IsCode 24 8 6 C) (h : 88 ≤ C.card) :
    ∃ L E : Code, Pack24 L ∧ Arc24 L E := by
  have h3 : Cap C 3 1 := pack hc (by decide)
  have h2 : Cap C 2 5 := step hc h3 (by decide)
  have h1 := CyclicLink.cap22 C hc h
  have t := deficit hc h1 (h:=0) (A:=∅) rfl
  rw [show deg C ∅ = #C by simp [deg]] at t
  have ds (i : Fin 24) : deg C {i} = 22 := by
    have b := single_le_sum (f:=fun x => 22 - deg C (insert x ∅))
      (fun _ _ => Nat.zero_le _) (show i ∈ univ \ (∅ : W) by simp)
    have := h1 {i} (by simp)
    change 22 - deg C {i} ≤ _ at b
    omega
  let P := C.filter (0 ∈ ·)
  let Q := C.filter (0 ∉ ·)
  have p (A) (ha : A ∈ P) : A ∈ C ∧ 0 ∈ A := mem_filter.mp ha
  have q (A) (ha : A ∈ Q) : A ∈ C ∧ 0 ∉ A := mem_filter.mp ha
  have pi := inj P (fun A ha B hb => iff_of_true (p A ha).2 (p B hb).2)
  have qi := inj Q (fun A ha B hb => iff_of_false (q A ha).2 (q B hb).2)
  have pc : #P = 22 := by simpa [deg,P] using ds 0
  have qc : #Q = 66 := by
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
  · intro x; rw [split,image_singleton,ds]
  · intro x y e
    rw [split]
    exact h2 _ (by rw [card_image_of_injective _ (Fin.succ_injective 23)]; simp [e])
  · intro S hs
    exact (Nat.le_add_left _ _).trans ((split S).le.trans (h3 _ (by
      rw [card_image_of_injective _ (Fin.succ_injective 23),hs])))
end Rook
#print axioms Rook.reduce24
