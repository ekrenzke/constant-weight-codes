import Base29
open Finset CWBounds
namespace K8

theorem E2_sym (C : Fam) (x y : P) : E2 C x y = E2 C y x := by
  have h := edge_sym C x y
  by_cases e : x = y
  · subst y; rfl
  simp [edge,e,Ne.symm e] at h
  simp [E2,e,Ne.symm e,h]

theorem E2_sum {C : Fam} (h : IsCode 29 12 8 C) (x : P) :
    ∑ y, E2 C x y = 8 * loss C x := by
  simp [E2, sum_sub_distrib, sum_add_distrib,pair_sum h, P,loss]
  ring

theorem AE2 {C : Fam} (h : IsCode 29 12 8 C) {u : Word} (hu : u ∈ C) (x : P) :
    ∑ y ∈ u, E2 C x y = (∑ v ∈ star C x, D u v) + 2 * loss C x := by
  have pp : ∑ y ∈ u, pair C x y = ∑ v ∈ star C x, dot u v := by
    unfold pair deg
    rw [sum_comm]
    apply sum_congr rfl; intro v _
    simp [inc,dot,← filter_mem_eq_inter]
  simp only [E2,D,cap,sum_sub_distrib,sum_add_distrib,pp]
  simp [h.1 u hu, star_card, loss]
  simp [star,hu]
  split <;> ring

theorem E2_sq {C : Fam} (h : IsCode 29 12 8 C) (x y : P) :
    ∑ z, E2 C x z * E2 C y z = 6 * E2 C x y + 2 * loss C x * loss C y -
      ∑ u ∈ star C x, ∑ v ∈ star C y, D u v := by
  have pp : ∑ z, pair C x z * E2 C y z =
      (∑ u ∈ star C x, ∑ v ∈ star C y, D u v) + deg C x * (2 * loss C y) := by
    simp only [pair,deg,sum_mul]
    rw [sum_comm]
    have iden (u : Word) (hu : u ∈ star C x) :
        ∑ z, inc u z * E2 C y z = (∑ v ∈ star C y, D u v) + 2 * loss C y := by
      rw [← AE2 h (mem_filter.mp hu).1 y]
      simp [inc]
    rw [sum_congr rfl iden,sum_add_distrib,sum_const,nsmul_eq_mul,star_card]
    rw [← sum_mul]; rfl
  conv_lhs => arg 2; ext z; lhs; unfold E2
  simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,pp]
  rw [← mul_sum,E2_sum h y]
  simp [E2_sym C y x,loss]
  ring

theorem gram2 {C : Fam} (h : IsCode 29 12 8 C) (x y : P) :
    ∑ z, E2 C x z * E2 C y z = 6 * E2 C x y + 2 * loss C x * loss C y -
      ∑ u ∈ star C x, ∑ v ∈ star C y, D u v := E2_sq h x y

theorem ae {C : Fam} (h : IsCode 29 12 8 C) {u : Word} (hu : u ∈ C) (x : P) :
    ∑ y ∈ u, E2 C x y = 2 * loss C x + ∑ v ∈ star C x, D u v := by
  rw [AE2 h hu x, add_comm]
end K8
