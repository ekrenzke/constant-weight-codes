import Inter29
open Finset CWBounds
namespace K8

-- Sum the word deficits incident to y. The four low points contribute
-- their pair multiplicities; the unique degree-eight point subtracts two.
theorem budget {C : Fam} {x y : P} (o : One C x) (hy : loss C y = 1) :
    ∑ r ∈ star C y, ∑ w ∈ C, D r w = 6 - L C y := by
  have hx : y ≠ x := by intro e; rw [e,o.hx] at hy; contradiction
  have hxy := incident o.h y x o.hx
  simp [edge,hx] at hxy
  have lp (z : P) : loss C z - 1 =
      (if z ∈ low C then 1 else 0) - (if z = x then 1 else 0) := by
    by_cases h : z = x
    · subst z; simp [low,o.hx]
    rcases (lows o).2.1 z h with a|a <;> simp [low,h,a]
  have rs (r : Word) (hr : r ∈ star C y) :
      ∑ w ∈ C, D r w = (∑ z ∈ low C, inc r z) - inc r x := by
    rw [NF.row o.h o.hc (mem_filter.mp hr).1]
    simp_rw [lp]
    rw [sum_sub_distrib]
    simp [inc,inter_comm]
  have q (z : P) (hz : z ∈ low C) : pair C y z = 2 - E2 C y z := by
    have h : y ≠ z := by
      intro e
      have hz' := (mem_filter.mp hz).2
      rw [e,hz'] at hy; contradiction
    simp [E2,h]
  rw [sum_congr rfl rs,sum_sub_distrib,sum_comm]
  change (∑ z ∈ low C, pair C y z) - pair C y x = _
  rw [sum_congr rfl q,sum_sub_distrib,sum_const,(lows o).1]
  unfold L
  norm_num
  omega
end K8
