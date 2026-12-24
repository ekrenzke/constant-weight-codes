import Inter29
open Finset CWBounds
namespace K8
set_option maxHeartbeats 800000

theorem double {C : Fam} {x : P} (o : One C x) : ∃ u v s t, Duo C u v ∧ Duo C s t ∧ s ≠ u ∧ s ≠ v := by
  obtain ⟨a,ha,b,hb,d⟩ := dis o
  refine ⟨a,b,?_⟩
  by_contra no
  have exc (u : Word) (hu : u ∈ C) (v : Word) (hv : v ∈ C) (e : D u v = 2) : u = a ∨ u = b := by
    by_contra! z
    exact no ⟨u,v,⟨ha,hb,d⟩,⟨hu,hv,e⟩,z⟩
  have m (u : Word) (hu : u ∈ C) (v : Word) (hv : v ∈ C) :
      D u v ≤ dot u v * D u v + ((if u = a then if v = b then 2 else 0 else 0) + (if u = b then if v = a then 2 else 0 else 0)) := by
    have n : 0 ≤ D u v := sub_nonneg.mpr (dot_le o.h u hu v hv)
    by_cases l : 1 ≤ dot u v
    · have := le_mul_of_one_le_left n l
      split_ifs <;> omega
    have ne : u ≠ v := by
      rintro rfl; simp [dot,o.h.1 u hu] at l
    have t : dot u v = 0 := by unfold dot at *; omega
    have e : D u v = 2 := by simp [D,cap,ne,t]
    have f : D v u = 2 := by have s : dot v u = dot u v := by rw [dot,dot,inter_comm]
                             simp [D,cap,Ne.symm ne,s,t]
    have := exc u hu v hv e
    have := exc v hv u hu f
    rw [t,e]; split_ifs <;> simp_all only [zero_mul] <;> grind
  have lim : ∑ u ∈ C, ∑ v ∈ C, D u v ≤ (∑ x, ∑ u ∈ star C x, ∑ v ∈ star C x, D u v) + 4 := by
    have r := sum_le_sum (fun u hu => sum_le_sum (m u hu))
    simp only [sum_add_distrib] at r
    have c (w z : Word) (hw : w ∈ C) (hz : z ∈ C) :
        ∑ u ∈ C, ∑ v ∈ C, (if u = w then if v = z then (2 : ℤ) else 0 else 0) = 2 := by
      rw [sum_comm]; simp [hw,hz]
    rw [c a b ha hb,c b a hb ha] at r
    refine r.trans (le_of_eq ?_)
    congr 1
    have starSum (x : P) (_ : x ∈ univ) :
        ∑ u ∈ star C x, ∑ v ∈ star C x, D u v =
        ∑ u ∈ C, ∑ v ∈ C, inc u x * inc v x * D u v := by
      simp [star, sum_filter, inc, ite_mul]
      apply sum_congr rfl
      intro u _
      by_cases hx : x ∈ u <;> simp [hx]
    rw [sum_congr rfl starSum, sum_comm (s := univ) (t := C)]
    apply sum_congr rfl
    intro u hu
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    rw [← sum_mul]
    have g : ∑ x, inc u x * inc v x = dot u v := by
      simp [dot, inc, ← filter_mem_eq_inter, inter_comm v u]
    rw [g]
  have r := sum_le_sum (s := univ) (fun y _ => NF.upperStar o.h y)
  rw [NF.rows o.h o.hc] at lim
  obtain ⟨hl,h,_⟩ := lows o
  have f (y : P) (_ : y ∈ univ) : deg C y * (loss C y - 1) - loss C y * (loss C y - 1) =
      (if loss C y = 2 then 4 else 0) - (if y = x then 8 else 0) := by
    have g : deg C y = 8 - loss C y := by unfold loss; omega
    rw [g]
    by_cases e : y = x
    · subst y; norm_num [o.hx]
    rcases h y e with a|a <;> norm_num [e,a]
  have eq := sum_congr rfl f
  rw [sum_sub_distrib,sum_sub_distrib] at eq
  unfold low at hl
  simp [← sum_filter, hl] at eq
  omega
end K8
