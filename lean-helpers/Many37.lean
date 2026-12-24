import Base37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

theorem many37 {A} (ha : A ∈ rogue P.C) (h : ∀ i ∈ A, deg (rogue P.C) i = 5) : #P.V = 1 := by
  have hn : Fintype.card Pt = 43 := by simp [Pt]
  have b : ∑ _i ∈ A, (6 : ℤ) ≤ ∑ i ∈ A, defect (core P.C) i := by
    apply sum_le_sum
    intro i hi
    rw [split_defect, h i hi]
    have := (low hn P.pack ha hi).1
    omega
  rw [sum_const, nsmul_eq_mul, P.pack.w _ (mem_filter.mp ha).1, rogue_sum P.pack ha] at b
  have ct := cost_total hn P.pack
  rw [P.size] at ct
  have one (i : Pt) : defect P.C i ≤ 1 := by
    have t : cost P.C i ≤ ∑ j, cost P.C j :=
      single_le_sum (f := cost P.C) (fun j _ => cost_pos hn P.pack j) (mem_univ i)
    by_contra! hgt
    have hd : 0 ≤ deg (rogue P.C) i := by unfold deg; omega
    have hp : 0 < cost P.C i := by
      rw [cost, split_defect]
      exact mul_pos (by omega) (by omega)
    omega
  have e : (#P.V : ℤ) = ∑ i, (1 - defect P.C i) := by
    rw [V, ExtendPlane.count]
    apply sum_congr rfl
    intro i _
    have := regular hn P.pack i
    have := one i
    split <;> omega
  rw [sum_sub_distrib, total hn P.pack, P.size, sum_const, card_univ, hn, nsmul_eq_mul] at e
  omega

#print axioms many37
end Cap37.State
