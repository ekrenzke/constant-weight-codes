import Singleton23
open CWBounds Finset SmallLeave
namespace Rook
set_option maxHeartbeats 1000000
theorem lowcap {C : Code} (hc : IsCode 23 8 6 C) (y : Y) {P : Finset Y} (m : P ⊆ L C y) :
    2*(∑ x ∈ P, h C x y) + 22 + P.card ≤
      2*(L C y).card + 4*(∑ x, D C y x) + iScore C y + P.card^2 + 2*(∑ x ∈ P, I C x y) := by
  have a := Single.holes hc y
  have b : (∑ x ∈ P, h C x y) ≤ ∑ x ∈ P, ((∑ z ∈ L C y, U C y x z) + I C x y) := by
    apply sum_le_sum; intro x n
    have u := splitU hc (neqL (m n))
    have v := h_add hc (neqL (m n)).symm
    rw [swapD] at u;omega
  rw [sum_add_distrib] at b
  have c : (∑ x ∈ P, ∑ z ∈ P, U C y x z) + P.card ≤ P.card^2 := by
    have t : (∑ x ∈ P, ((∑ z ∈ P, U C y x z) + 1)) ≤ ∑ _x ∈ P, P.card := by
      apply sum_le_sum;intro x n
      have u : (∑ z ∈ P.erase x, U C y x z) ≤ ∑ _z ∈ P.erase x, 1 := sum_le_sum fun z _ => leU
      have v := add_sum_erase P (fun z => U C y x z) n
      simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem n] at u
      rw [show U C y x x = 0 by simp [U]] at v
      have := card_pos.mpr (show P.Nonempty from ⟨x,n⟩);omega
    simpa [sum_add_distrib,pow_two] using t
  have d : (∑ z ∈ P, ∑ x ∈ L C y \ P, U C y z x) ≤ ∑ x ∈ L C y \ P, ∑ z ∈ L C y, U C y x z := by
    rw [sum_comm];apply sum_le_sum;intro x _
    rw [sum_congr rfl (show ∀ z ∈ P, U C y z x = U C y x z from fun _ _ => flipU)]
    exact sum_le_sum_of_subset m
  have e := sum_sdiff m (f:=fun x => ∑ z ∈ L C y, U C y x z)
  have f := sum_congr (s₁:=P) rfl fun x _ => sum_sdiff m (f:=U C y x)
  rw [sum_add_distrib] at f; omega
end Rook
#print axioms Rook.lowcap
