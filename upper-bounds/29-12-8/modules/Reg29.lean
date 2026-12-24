import Base29
open Finset CWBounds
namespace K8

-- At degree seven, equality throughout the star second moment bound.
theorem reg {C : Fam} (h : IsCode 29 12 8 C) {x : P} (hx : loss C x = 1) :
    (∀ y, E2 C x y = 0 ∨ E2 C x y = 1) ∧
    (∀ u ∈ star C x, ∀ v ∈ star C x, D u v = 0) := by
  have i (y : P) (_ : y ∈ univ) : edge C x y ≤ (edge C x y)^2 := by
    rcases le_or_gt (edge C x y) 0 with s | s
    · exact s.trans (sq_nonneg _)
    · have : 1 ≤ edge C x y := by omega
      nlinarith
  have e : ∑ y, edge C x y = ∑ y, (edge C x y)^2 := by
    refine le_antisymm (sum_le_sum i) ?_
    rw [edge_sum h, hx]
    have l := sq_le h x
    rw [hx] at l
    linarith
  constructor
  · intro y
    have p := eq_at i e (mem_univ y)
    by_cases hy : x = y
    · right; subst y; simp [E2,pair_diag]; unfold loss at hx; omega
    · have a : edge C x y * (edge C x y - 1) = 0 := by linarith
      have b := mul_eq_zero.mp a
      simp [edge, E2, hy] at b ⊢
      omega
  · rw [edge_sum h, squares h, hx] at e
    have t : ∑ u ∈ star C x, ∑ v ∈ star C x, dot u v =
        ∑ u ∈ star C x, ∑ v ∈ star C x, cap u v := by
      rw [← gram, caps]; linarith
    have d (u : Word) (hu : u ∈ star C x) (v : Word) (hv : v ∈ star C x) :=
      dot_le h u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
    intro u hu v hv
    exact sub_eq_zero.mpr (eq_at (d u hu) (eq_at (fun w hw => sum_le_sum (d w hw)) t hu) hv).symm
end K8
