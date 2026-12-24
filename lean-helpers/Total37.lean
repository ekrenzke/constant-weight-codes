import Shape37

namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

/-- Each rogue contains two W points, each of which can be on at most
three rogues and contributes at least two to the second factorial moment.
The energy identity now bounds the number of rogues by 90/13. -/
theorem tot37 (g : P.Good) (hv : 4 ≤ #P.V) : #(rogue P.C) ≤ 6 := by
  have hn : Fintype.card Pt = 43 := Fintype.card_fin _
  have en : ∑ A ∈ P.C, miss P.C A = (#(rogue P.C) : ℤ) * 3 := by
    calc
      _ = ∑ A ∈ rogue P.C, miss P.C A := by
        symm
        apply sum_subset (filter_subset _ _)
        intro A ha h
        by_contra ne
        exact h (mem_filter.mpr ⟨ha, ne⟩)
      _ = ∑ _ ∈ rogue P.C, (3 : ℤ) := sum_congr rfl fun _ ha => (P.shape37 g hv ha).1
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have inc : ∑ i ∈ P.W, deg (rogue P.C) i = (#(rogue P.C) : ℤ) * 2 := by
    rw [deg_sum]
    have e : ∀ A ∈ rogue P.C, (#(P.W ∩ A) : ℤ) = 2 := by
      intro A ha
      rw [inter_comm, (P.shape37 g hv ha).2.1]
      norm_num
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
  let f := fun i => defect P.C i * (defect P.C i - 2) + defect P.C i
  have pos (i : Pt) : 0 ≤ f i := by
    have d := regular hn P.pack i
    unfold f
    by_cases z : defect P.C i = 0
    · simp [z]
    have t := mul_nonneg d (show 0 ≤ defect P.C i - 1 by omega)
    linarith only [t]
  have le (i) (hi : i ∈ P.W) : 2 * deg (rogue P.C) i ≤ 3 * f i := by
    have d := (mem_filter.mp hi).2
    have t := P.p37 hv (show 1 ≤ defect P.C i by omega)
    rw [split_defect] at t
    have := mul_nonneg (regular hn P.pack i) (show 0 ≤ defect P.C i - 2 by omega)
    unfold f
    omega
  have b := sum_le_sum le
  rw [← mul_sum, inc, ← mul_sum] at b
  have e := sum_le_sum_of_subset_of_nonneg (f:=f) (subset_univ P.W) (fun i _ _ => pos i)
  dsimp only [f] at e
  rw [sum_add_distrib (s:=univ), total hn P.pack, P.size] at e
  have m := moments hn P.pack
  rw [en, P.size] at m
  dsimp only [f] at b
  omega

end Cap37.State
