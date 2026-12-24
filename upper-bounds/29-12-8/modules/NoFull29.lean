import Base29
open Finset CWBounds
namespace K8
set_option maxHeartbeats 800000

namespace NF
variable {C : Fam}

theorem total (h : IsCode 29 12 8 C) (hc : C.card = 25) :
    ∑ x, (loss C x - 1) = 3 := by
  unfold loss
  rw [sum_sub_distrib, sum_sub_distrib, deg_sum h.1]
  norm_num [P,hc]

theorem row (h : IsCode 29 12 8 C) (hc : C.card = 25) {u : Word} (hu : u ∈ C) :
    ∑ v ∈ C, D u v = ∑ x ∈ u, (loss C x - 1) := by
  have s (v : Word) (_ : v ∈ C) : dot u v = ∑ x ∈ u, inc v x := by
    simp [dot,inc,← filter_mem_eq_inter]
  unfold D
  rw [sum_sub_distrib, sum_congr rfl s, sum_comm (s := C) (t := u)]
  simp [cap, sum_add_distrib,hu,hc,loss,deg,sum_sub_distrib,h.1 u hu]
  omega

theorem meet (h : IsCode 29 12 8 C) (hc : C.card = 25) (hn : ∀ x, loss C x ≠ 0)
    {u v : Word} (hu : u ∈ C) (hv : v ∈ C) : 1 ≤ dot u v := by
  by_contra! h0
  have hd : Disjoint u v := Finset.disjoint_iff_inter_eq_empty.mpr (by
    apply card_eq_zero.mp
    unfold dot at h0; omega)
  have a (x : P) (_ : x ∈ univ) (_ : x ∉ u ∪ v) : 0 ≤ loss C x - 1 := by
    have := deg_bound h x; have := hn x; omega
  have lim := sum_le_sum_of_subset_of_nonneg (subset_univ (u ∪ v)) a
  rw [total h hc,sum_union hd,← row h hc hu,← row h hc hv] at lim
  have ss (w : Word) (hw : w ∈ C) (z : Word) (hz : z ∈ C) :=
    single_le_sum (f := D w) (fun y hy => sub_nonneg.mpr (dot_le h w hw y hy)) hz
  have p := ss u hu v hv
  have q := ss v hv u hu
  unfold D cap dot at p q lim
  unfold dot at h0
  rw [inter_comm v u] at q
  split_ifs at p q <;> omega

theorem upperStar (h : IsCode 29 12 8 C) (x : P) :
    ∑ u ∈ star C x, ∑ v ∈ star C x, D u v ≤ loss C x * (loss C x - 1) := by
  have e : ∑ y, edge C x y ≤ ∑ y, (edge C x y)^2 := by
    apply sum_le_sum
    intro y _
    rcases le_or_gt (edge C x y) 0 with a | a
    · exact a.trans (sq_nonneg _)
    · have : 1 ≤ edge C x y := a; nlinarith
  rw [edge_sum h, squares h, gram] at e
  simp only [D, sum_sub_distrib, caps]
  linarith

theorem cover (h : IsCode 29 12 8 C) (hm : ∀ u ∈ C, ∀ v ∈ C, 1 ≤ dot u v) :
    ∑ u ∈ C, ∑ v ∈ C, D u v ≤ ∑ x, ∑ u ∈ star C x, ∑ v ∈ star C x, D u v := by
  have starSum (x : P) (_ : x ∈ univ) :
      ∑ u ∈ star C x, ∑ v ∈ star C x, D u v =
      ∑ u ∈ C, ∑ v ∈ C, inc u x * inc v x * D u v := by
    simp [star, sum_filter, inc, ite_mul]
    apply sum_congr rfl
    intro u _
    by_cases hx : x ∈ u <;> simp [hx]
  rw [sum_congr rfl starSum, sum_comm (s := univ) (t := C)]
  apply sum_le_sum
  intro u hu
  rw [sum_comm]
  apply sum_le_sum
  intro v hv
  rw [← sum_mul]
  have g : ∑ x, inc u x * inc v x = dot u v := by
    simp [dot, inc, ← filter_mem_eq_inter, inter_comm v u]
  rw [g]
  exact le_mul_of_one_le_left (sub_nonneg.mpr (dot_le h u hu v hv)) (hm u hu v hv)

theorem rows (h : IsCode 29 12 8 C) (hc : C.card = 25) : ∑ u ∈ C, ∑ v ∈ C, D u v = ∑ x, deg C x * (loss C x - 1) := by
    rw [sum_congr rfl (fun _ hu => NF.row h hc hu)]
    simp only [deg,sum_mul]
    rw [sum_comm (s := univ) (t := C)]
    apply sum_congr rfl
    intro u _
    simp [inc, ite_mul]

end NF

theorem noFull {C : Fam} (h : IsCode 29 12 8 C) (hc : C.card = 25)
    (hn : ∀ x, loss C x ≠ 0) : ∃ x, loss C x = 4 := by
  by_contra! no
  have nn (x : P) (_ : x ∈ univ) : 0 ≤ loss C x - 1 := by
    have := deg_bound h x; have := hn x; omega
  have small (x : P) : loss C x ≤ 3 := by
    have ss := single_le_sum nn (mem_univ x)
    rw [NF.total h hc] at ss
    have := no x; omega
  have lim := (NF.cover h (fun _ hu _ hv => NF.meet h hc hn hu hv)).trans (sum_le_sum (fun x _ => NF.upperStar h x))
  rw [NF.rows h hc] at lim
  have l := sum_le_sum (s := univ) fun x hx =>
    mul_le_mul_of_nonneg_right (show 5 ≤ deg C x by have := small x; unfold loss at this; omega) (nn x hx)
  have r := sum_le_sum (s := univ) fun x hx => mul_le_mul_of_nonneg_right (small x) (nn x hx)
  have f := (l.trans lim).trans r
  rw [← mul_sum, ← mul_sum, NF.total h hc] at f
  omega
end K8
