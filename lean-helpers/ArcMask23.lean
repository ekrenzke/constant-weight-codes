import Bound23
open Finset
namespace Rook

def mask (w : Word) : ℕ := ∑ x ∈ w, 2 ^ x.val

lemma mask_aux (w : Word) (n : ℕ) (hw : ∀ x ∈ w, x.val < n) :
    mask w < 2^n ∧ ∀ i : ℕ, (mask w).testBit i = true ↔ ∃ x ∈ w, x.val = i := by
  induction n generalizing w with
  | zero =>
    have : w = ∅ := eq_empty_of_forall_notMem fun x h => Nat.not_lt_zero _ (hw x h)
    simp [this,mask]
  | succ n ih =>
    by_cases h : ∃ x ∈ w, x.val = n
    · obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨lt,b⟩ := ih (w.erase x) (by
        intro y hy
        obtain ⟨ne,e⟩ := mem_erase.mp hy
        exact lt_of_le_of_ne (Nat.le_of_lt_succ (hw y e)) (fun eq => ne (Fin.ext eq)))
      have em : mask w = 2^x.val + mask (w.erase x) := by
        unfold mask; exact (add_sum_erase _ _ hx).symm
      rw [em]
      constructor
      · rw [pow_succ]; omega
      · intro i
        rw [show 2^x.val + mask (w.erase x) = 2^x.val ||| mask (w.erase x) by
          simpa using Nat.two_pow_add_eq_or_of_lt lt 1]
        simp only [Nat.testBit_or, Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,b,mem_erase]
        grind
    · obtain ⟨lt,b⟩ := ih w (by intro y hy; have := hw y hy; have ne : y.val ≠ n := fun e => h ⟨y,hy,e⟩; omega)
      exact ⟨lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),b⟩

lemma mask_iff (w : Word) (i : ℕ) : (mask w).testBit i = true ↔ ∃ x ∈ w, x.val = i :=
  (mask_aux w 23 (fun x _ => x.isLt)).2 i

lemma bit_mask (w : Word) (x : Y) : (mask w).testBit x.val = true ↔ x ∈ w := by
  rw [mask_iff]; simp [Fin.val_inj]

lemma mask_sub (a b : Word) : mask a &&& mask b = mask a ↔ a ⊆ b := by
  constructor
  · intro h x hx
    have t := (bit_mask a x).mpr hx
    apply (bit_mask b x).mp
    rw [← h,Nat.testBit_and] at t
    exact (Bool.and_eq_true _ _ |>.mp t).2
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases p : (mask a).testBit i = true
    · obtain ⟨x,hx,rfl⟩ := (mask_iff _ _).mp p
      simp [p,(bit_mask b x).mpr (h hx)]
    · simp [p]
end Rook
