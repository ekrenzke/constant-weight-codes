import Cut86
import Arc85
namespace Rook
open Finset SmallLeave
abbrev cutOK85 := cutOK86
theorem cut85 {L C : Code} (h : Arc85 L C) (k : ℕ) (q : List ℕ) (hq : cutOK85 k q = true) :
    (C.filter fun w => q.contains (mask w)).card ≤ k := by
  have aux (a b : Word) (ha : a ∈ C) (hb : b ∈ C) (hc : clash86 (mask a) (mask b)) : a = b := by
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (clash_sound86 _ _ hc)
    have le := h.three s hc
    exact card_le_one.mp le a (mem_filter.mpr ⟨ha,hs.trans inter_subset_left⟩) b (mem_filter.mpr ⟨hb,hs.trans inter_subset_right⟩)
  induction k generalizing q with
  | zero =>
    cases q <;> simp_all [cutOK86]
  | succ k prev =>
    induction q with
    | nil => simp
    | cons x xs ih =>
      have hh : (∀ u ∈ xs, clash86 x u = true) ∨ cutOK86 k (xs.filter fun y => !clash86 x y) = true := by
        cases k with
        | zero => exact Or.inl (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hq).1)
        | succ k => exact Or.inr (Bool.and_eq_true _ _ |>.mp hq).1
      have ht : cutOK86 (k+1) xs := by
        cases k <;> exact (Bool.and_eq_true _ _ |>.mp hq).2
      by_cases hx : ∃ w ∈ C, mask w = x
      · obtain ⟨a,ha,rfl⟩ := hx
        let ys := xs.filter fun y => !clash86 (mask a) y
        have hy : cutOK86 k ys := by
          rcases hh with h|h
          · have hnil : ys = [] := by
              rw [List.eq_nil_iff_forall_not_mem]
              intro z hz
              obtain ⟨hz1,hz2⟩ := List.mem_filter.mp hz
              simp [h _ hz1] at hz2
            rw [hnil]
            match k with
            | 0 | 1 | _+2 => rfl
          · exact h
        refine le_trans (b := #(insert a (C.filter fun w => ys.contains (mask w)))) (card_le_card ?_)
          (le_trans (card_insert_le ..) (Nat.add_le_add_right (prev ys hy) 1))
        intro b hb
        simp only [mem_filter,List.contains_iff,List.mem_cons] at hb
        obtain ⟨hb,hb'⟩ := hb
        rcases hb' with he|he
        · apply mem_insert.mpr; left; ext i; simp [← bit_mask,he]
        by_cases hc : clash86 (mask a) (mask b)
        · exact mem_insert.mpr (Or.inl (aux _ _ ha hb hc).symm)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hb,List.contains_iff.mpr
            (List.mem_filter.mpr ⟨he,by simp [hc]⟩)⟩))
      · refine le_trans (card_le_card ?_) (ih ht)
        intro b hb
        simp only [mem_filter,List.contains_iff,List.mem_cons] at hb ⊢
        exact ⟨hb.1,hb.2.resolve_left (fun h => hx ⟨b,hb.1,h⟩)⟩
#print axioms cut85
end Rook
