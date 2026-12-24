import Base29
open Finset CWBounds
namespace K8

-- Every star row meets every other row twice. Counting incidences
-- in the row leaves one unit of loss beyond the seven forced losses.
theorem lows {C : Fam} {x : P} (o : One C x) :
    (low C).card = 4 ∧ (∀ y, y ≠ x → loss C y = 1 ∨ loss C y = 2) ∧
    (∀ u ∈ star C x, (u ∩ low C).card = 1) := by
  let e := fun y => loss C y - (1 - (if x = y then 1 else 0))
  have pos (y : P) : 0 ≤ e y := by
    by_cases h : x = y
    · subst y; simp [e,o.hx]
    have := o.uniq y (Ne.symm h)
    have := deg_bound o.h y
    simp [e,h]; omega
  have row (u : Word) (hu : u ∈ star C x) : ∑ y ∈ u, e y = 1 := by
    obtain ⟨a,b⟩ := mem_filter.mp hu
    have w := o.h.1 u a
    have aux (v : Word) (hv : v ∈ C) : (∑ y ∈ u, inc v y) = cap u v := by
      by_cases h : u = v
      · subst v; simp [inc,cap,w]
      simp [inc,cap,h,exact_full o.h o.hx hu hv h]
    have d : ∑ y ∈ u, deg C y = 56 := by
      unfold deg
      rw [sum_comm, sum_congr rfl aux]
      unfold cap
      simp [sum_add_distrib,o.hc,a]
    simp only [e,loss,sum_sub_distrib,d]
    norm_num [b,w]
  have two (y : P) (ne : y ≠ x) : loss C y = 1 ∨ loss C y = 2 := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (star (star C x) y).card by
      rw [joint_card o.h o.hx ne.symm]; decide)
    obtain ⟨ha,hb⟩ := mem_filter.mp hu
    have le := single_le_sum (f := e) (fun i _ => pos i) hb
    rw [row u ha] at le
    have lo := pos y
    simp [e,Ne.symm ne] at le lo
    omega
  have count (u : Word) : ∑ y ∈ u, e y = ((u ∩ low C).card : ℤ) := by
    have aux (y : P) (_ : y ∈ u) : e y = if y ∈ low C then 1 else 0 := by
      by_cases h : y = x
      · subst y; simp [low,e,o.hx]
      rcases two y h with r|r <;> simp [e,low,Ne.symm h,r]
    rw [sum_congr rfl aux]
    simp [← filter_mem_eq_inter]
  refine ⟨?_,two,?_⟩
  · have s := count univ
    simp only [e,loss,sum_sub_distrib,deg_sum o.h.1,o.hc] at s
    norm_num [P] at s
    omega
  · intro u hu
    have := row u hu
    rw [count] at this
    omega
end K8
