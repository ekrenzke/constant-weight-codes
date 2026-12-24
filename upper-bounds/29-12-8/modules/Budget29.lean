import Base29
open Finset CWBounds
namespace K8
namespace Budget
variable {C : Fam}

def R (C : Fam) (u : Word) := ∑ v ∈ C, D u v
def r (C : Fam) (x : P) : ℤ := if loss C x = 1 then 1 else 0
def b (C : Fam) (x : P) := loss C x - 2 + r C x

theorem total (h : IsCode 29 12 8 C) (hc : C.card = 24) :
    ∑ x, (loss C x - 1) = 11 := by
  unfold loss
  rw [sum_sub_distrib, sum_sub_distrib, deg_sum h.1]
  norm_num [P,hc]

theorem row (h : IsCode 29 12 8 C) (hc : C.card = 24) {u : Word} (hu : u ∈ C) :
    R C u = ∑ x ∈ u, (loss C x - 1) - 2 := by
  have s (v : Word) (_ : v ∈ C) : dot u v = ∑ x ∈ u, inc v x := by
    simp [dot,inc,← filter_mem_eq_inter]
  unfold R D
  rw [sum_sub_distrib, sum_congr rfl s, sum_comm (s := C) (t := u)]
  simp [cap, sum_add_distrib,hu,hc,loss,deg,sum_sub_distrib,h.1 u hu]
  omega

theorem rows (h : IsCode 29 12 8 C) (hc : C.card = 24) :
    ∑ u ∈ C, R C u = ∑ x, deg C x * (loss C x - 1) - 48 := by
  rw [sum_congr rfl (fun _ hu => row h hc hu), sum_sub_distrib]
  simp only [deg,sum_mul]
  rw [sum_comm (s := univ) (t := C)]
  simp [inc,ite_mul,hc]

theorem full (h : IsCode 29 12 8 C) (hc : C.card = 24) {x : P} (hx : loss C x = 0) :
    ∑ u ∈ C, R C u ≤ 16 := by
  have s (y : P) (_ : y ∈ univ) : deg C y * (loss C y - 1) ≤
      6 * (loss C y - 1) - (if y = x then 2 else 0) := by
    by_cases e : y = x
    · subst y; simp [hx]; unfold loss at hx; omega
    rw [ite_eq_right e]
    unfold loss
    rcases le_or_gt (deg C y) 6 with a | a
    · nlinarith
    · have : 7 ≤ deg C y := a; nlinarith
  have t := sum_le_sum s
  rw [sum_sub_distrib,← mul_sum,total h hc] at t
  simp at t
  rw [rows h hc]; omega

theorem bound (h : IsCode 29 12 8 C) (hc : C.card = 24) (hn : ∀ x, 1 ≤ loss C x) :
    ∑ u ∈ C, R C u ≤ 18 - 2 * ∑ x, b C x := by
  have s (y : P) (_ : y ∈ univ) : deg C y * (loss C y - 1) ≤
      6 * (loss C y - 1) - 2 * b C y := by
    have := hn y
    unfold b r
    split <;> unfold loss at *
    · nlinarith
    · by_cases a : deg C y = 6
      · nlinarith
      · have : deg C y ≤ 5 := by omega
        nlinarith
  have t := sum_le_sum s
  rw [sum_sub_distrib,← mul_sum,← mul_sum,total h hc] at t
  rw [rows h hc]; omega

theorem average (h : IsCode 29 12 8 C) (hc : C.card = 24) (hn : ∀ x, 1 ≤ loss C x) :
    ∃ x, loss C x = 1 ∧ (∑ u ∈ star C x, R C u) ≤ 5 := by
  have bn (x : P) : 0 ≤ b C x := by
    have := hn x; unfold b r; split <;> omega
  have count : ∑ x, r C x = 18 + ∑ x, b C x := by
    have := total h hc
    simp [b,sum_add_distrib,sum_sub_distrib,P] at this ⊢
    omega
  have cost (u : Word) (hu : u ∈ C) :
      (∑ x ∈ u, r C x) * R C u ≤ (5 + ∑ x, b C x) * R C u := by
    have nn : 0 ≤ R C u := sum_nonneg fun v hv => sub_nonneg.mpr (dot_le h u hu v hv)
    rcases eq_or_lt_of_le nn with e | pos
    · simp [← e]
    apply mul_le_mul_of_nonneg_right _ nn
    have lim := sum_le_sum_of_subset_of_nonneg (subset_univ u) (fun x _ _ => bn x)
    rw [row h hc hu] at pos
    simp [b,sum_add_distrib,sum_sub_distrib,h.1 u hu] at lim pos ⊢
    omega
  by_contra! no
  have low (x : P) (_ : x ∈ univ) :
      6 * r C x ≤ ∑ u ∈ C, (if x ∈ u then r C x else 0) * R C u := by
    by_cases hx : loss C x = 1
    · have t := no x hx
      simp [r,hx,ite_mul]
      simp [star,sum_filter] at t
      omega
    · simp [r,hx]
  have l := sum_le_sum low
  rw [← mul_sum,count,sum_comm] at l
  simp only [← sum_mul,← sum_filter,filter_mem_eq_inter,univ_inter] at l
  have t := l.trans (sum_le_sum cost)
  rw [← mul_sum] at t
  have nn : 0 ≤ ∑ x, b C x := sum_nonneg fun x _ => bn x
  have s := t.trans (mul_le_mul_of_nonneg_left (bound h hc hn) (by omega))
  nlinarith [sq_nonneg (2 * (∑ x, b C x) - 1)]
end Budget

open Budget in
theorem budget24 {C : Fam} (h : IsCode 29 12 8 C) (hc : C.card = 24) :
    ∃ x, loss C x ≤ 1 ∧ (∑ u ∈ star C x, ∑ v ∈ C, D u v) ≤ 5 ∧
      (∑ u ∈ C, ∑ v ∈ C, D u v) ≤ 16 + 2 * loss C x := by
  by_cases ex : ∃ x, loss C x = 0
  · obtain ⟨x,hx⟩ := ex
    refine ⟨x,by omega,?_,by simpa [hx,R] using full h hc hx⟩
    have z (u : Word) (hu : u ∈ star C x) (v : Word) (hv : v ∈ C) : D u v = 0 := by
      by_cases e : u = v
      · subst u; simp [D,cap,dot,h.1 v hv]
      simp [D,cap,dot,e,exact_full h hx hu hv e]
    rw [sum_eq_zero (fun u hu => sum_eq_zero (z u hu))]
    norm_num
  push Not at ex
  have hn (x : P) : 1 ≤ loss C x := by have := deg_bound h x; have := ex x; omega
  obtain ⟨x,hx,t⟩ := average h hc hn
  refine ⟨x,by omega,t,?_⟩
  have nn : 0 ≤ ∑ x, b C x := sum_nonneg fun y _ => by
    have := hn y; unfold b r; split <;> omega
  exact (bound h hc hn).trans (by omega)
end K8
