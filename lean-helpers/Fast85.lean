import Cut85
import Fast86
namespace Rook
open Finset SmallLeave
abbrev fastOK85 := fastOK86
theorem fast85 {L C : Code} (h : Arc85 L C) (k : ℕ) (q : List ℕ) (hq : fastOK85 k q = true) :
    (C.filter fun w => q.contains (mask w)).card ≤ k := by
  let T := C.filter fun w => q.contains (mask w)
  let f (w : Word) := q.idxOf (mask w)
  have lt (w) (hw : w ∈ T) : f w < q.length := List.idxOf_lt_length_of_mem (by simpa using (mem_filter.mp hw).2)
  have eq (w) (hw : w ∈ T) : q[f w]?.getD 0 = mask w := by
    rw [List.getElem?_eq_getElem (lt w hw)]
    exact List.getElem_idxOf (lt w hw)
  have inj : Set.InjOn f T := by
    intro x hx y hy e
    have he := eq x hx
    rw [e,eq y hy] at he
    ext i; simp only [← bit_mask,he]
  change #T ≤ _
  rw [← card_image_of_injOn inj]
  apply Nat.le_of_lt_succ; refine fastSound86 _ _ _ (k+1) _ ?_ ?_ hq
  · intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    simp [lt w hw]
  intro i hi j hj hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  rw [Nat.testBit_shiftRight]
  apply Prep86.rows_aux q q _ _ (lt _ ha) (lt _ hb)
  rw [eq _ ha,eq _ hb]
  by_contra! hc
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (clash_sound86 a b (by simpa using hc))
  apply hn; congr 1
  exact card_le_one.mp (h.three s hc) a (mem_filter.mpr ⟨(mem_filter.mp ha).1,hs.trans inter_subset_left⟩)
    b (mem_filter.mpr ⟨(mem_filter.mp hb).1,hs.trans inter_subset_right⟩)
#print axioms fast85
end Rook
