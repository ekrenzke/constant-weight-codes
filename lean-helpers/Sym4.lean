import Relabel4
open Finset
namespace Rook
set_option maxRecDepth 18000
set_option maxHeartbeats 32000000

def g4_0 : Equiv.Perm Y where
  toFun := ![0, 3, 1, 2, 10, 11, 12, 4, 5, 6, 7, 8, 9, 13, 14, 15, 18, 16, 17, 20, 21, 19, 22]
  invFun := ![0, 2, 3, 1, 7, 8, 9, 10, 11, 12, 4, 5, 6, 13, 14, 15, 17, 18, 16, 21, 19, 20, 22]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def g4_1 : Equiv.Perm Y where
  toFun := ![0, 3, 1, 2, 10, 12, 11, 6, 5, 4, 8, 7, 9, 18, 17, 16, 13, 15, 14, 20, 19, 21, 22]
  invFun := ![0, 2, 3, 1, 9, 8, 7, 11, 10, 12, 4, 6, 5, 16, 18, 17, 15, 14, 13, 20, 19, 21, 22]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def g4_2 : Equiv.Perm Y where
  toFun := ![0, 2, 3, 1, 7, 9, 8, 10, 12, 11, 4, 6, 5, 13, 15, 14, 21, 20, 19, 17, 16, 18, 22]
  invFun := ![0, 3, 1, 2, 10, 12, 11, 4, 6, 5, 7, 9, 8, 13, 15, 14, 20, 19, 21, 18, 17, 16, 22]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def g4_3 : Equiv.Perm Y where
  toFun := ![0, 3, 1, 2, 12, 10, 11, 6, 4, 5, 9, 7, 8, 15, 13, 14, 17, 18, 16, 19, 20, 21, 22]
  invFun := ![0, 2, 3, 1, 8, 9, 7, 11, 12, 10, 5, 6, 4, 14, 15, 13, 18, 16, 17, 19, 20, 21, 22]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def g4_4 : Equiv.Perm Y where
  toFun := ![0, 1, 2, 3, 4, 6, 5, 9, 8, 7, 11, 10, 12, 16, 18, 17, 13, 15, 14, 19, 21, 20, 22]
  invFun := ![0, 1, 2, 3, 4, 6, 5, 9, 8, 7, 11, 10, 12, 16, 18, 17, 13, 15, 14, 19, 21, 20, 22]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def g4_5 : Equiv.Perm Y where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 11, 12, 10, 16, 17, 18, 19, 20, 21, 13, 14, 15, 22]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 12, 10, 11, 19, 20, 21, 13, 14, 15, 16, 17, 18, 22]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def gens4 := [g4_0, g4_1, g4_2, g4_3, g4_4, g4_5]
lemma gens4_ok : ∀ e ∈ gens4, good4b e := by
  intro e he
  simp only [gens4,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def improves4b (m : ℕ) (e : Equiv.Perm Y) := decide (m < mask (act4 e (bits4 m)))
lemma reps4b : ∀ m ∈ arcs4, m.testBit 0 = true → m ∈ reps4 ∨
    gens4.any (improves4b m) = true := by decide +kernel

lemma reps4_ok : ∀ m ∈ arcs4, 0 ∈ bits4 m → m ∈ reps4 ∨
    ∃ e ∈ gens4, m < mask (act4 e (bits4 m)) := by
  intro m a b
  simpa only [List.any_eq_true, improves4b, decide_eq_true_eq] using reps4b m a (mem_filter.mp b).2

lemma seed4_rep {C : Code} (hc : Seed4 C) : ∃ (D : Code) (w : Word), Seed4 D ∧
    w ∈ outer4 D ∧ mask w ∈ reps4 := by
  obtain ⟨D,w,hd,m,z,h⟩ := maximal4 hc
  refine ⟨D,w,hd,m,?_⟩
  have t := reps4_ok _ (hd.arc m)
  rw [bits4_mask] at t
  rcases t z with a|⟨e,g,r⟩
  · exact a
  · exact (r.not_ge (h e (good4_ok (gens4_ok e g)))).elim
end Rook
