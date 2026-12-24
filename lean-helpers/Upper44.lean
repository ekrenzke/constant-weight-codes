import Base44
open Finset
namespace Cap44.State
variable (P : State)

private theorem bit (i : Pt) (hi : i ∈ P.L) : (P.t i : ℝ) = 0 ∨ (P.t i : ℝ) = 1 := by
  have h : P.t i ≤ 1 := P.tle i hi
  exact_mod_cast (show P.t i = 0 ∨ P.t i = 1 by omega)

private noncomputable def R (a T b : ℝ) := (1+a/6)/7 + b*((42+T)/35)
private noncomputable def cost (a T b : ℝ) :=
  21 * (R a T b)^2 + (2*R a T b*b+b^2)*T +
    (7-a)*(1-2*R a T b-2*b*a) + ((1+a/6)^2-2*(1+a/6)*(R a T b+b*a))
private noncomputable def adj (i j : Pt) : ℝ :=
  if j ∈ P.G i then 2*P.beta*(P.t j-(P.t i : ℝ)) else 0

private theorem rowCost (i : Pt) (hi : i ∈ P.L) :
    ∑ j ∈ P.L, (P.B i j ^ 2 + P.adj i j) = cost (P.t i) P.T P.beta := by
  let b := P.beta
  let a := (P.t i : ℝ)
  let r := R a P.T b
  have h : P.t i + #(P.G i ∩ P.L) = 7 :=
    (card_sdiff_add_card_inter _ _).trans (P.low i hi)
  have h' : a + (#(P.G i ∩ P.L) : ℝ) = 7 := by unfold a; exact_mod_cast h
  calc
    _ = ∑ j ∈ P.L, (r^2 + (2*r*b+b^2)*(P.t j : ℝ) +
        (if j ∈ P.G i then 1-2*r-2*b*a else 0) +
        (if j = i then (1+a/6)^2-2*(1+a/6)*(r+b*a) else 0)) := by
      apply sum_congr rfl
      intro j hj
      by_cases hji : j = i
      · subst j
        simp only [B, adj, P.loop, ite_false, ite_true, r, R, a, b]
        rcases P.bit i hi with e|e <;> rw [e] <;> ring
      · by_cases hG : j ∈ P.G i <;>
          simp only [B, adj, hji, hG, ite_false, ite_true, r, R, a, b] <;>
          rcases P.bit j hj with e|e <;> rw [e] <;> ring
    _ = _ := by
      have he : P.L.filter (· ∈ P.G i) = P.G i ∩ P.L := by ext; simp [and_comm]
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq' _ i, if_pos hi,
        ← sum_filter, he, sum_const, sum_const, P.size, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum,
        show (#(P.G i ∩ P.L) : ℝ) = 7-a by linarith]
      norm_num [cost, r, b, a, T]

private theorem cancel : ∑ i ∈ P.L, ∑ j ∈ P.L, P.adj i j = 0 := by
  have h : ∑ i ∈ P.L, ∑ j ∈ P.L, P.adj i j = -(∑ i ∈ P.L, ∑ j ∈ P.L, P.adj i j) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    have e : i ∈ P.G j ↔ j ∈ P.G i := ⟨P.sym i j, P.sym j i⟩
    simp only [adj, e]
    split <;> ring
  linarith

private theorem finalCost (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 21) :
    let b : ℝ := if z ≤ 8 then 13/100 else 9/100
    21 * cost 0 z b + (cost 1 z b - cost 0 z b)*z < 108 := by
  dsimp [cost, R]
  split
  · nlinarith [mul_le_mul_of_nonneg_left (show z ≤ 8 by assumption) hz]
  · nlinarith [show 0 ≤ (z-8)*(21-z) by apply mul_nonneg <;> linarith]

theorem upper : ∑ i ∈ P.L, ∑ j ∈ P.L, P.B i j ^ 2 < 108 := by
  have hu : P.T ≤ 21 := by
    calc
      _ ≤ ∑ _ ∈ P.L, (1:ℝ) := sum_le_sum fun i hi => by rcases P.bit i hi with h|h <;> linarith
      _ = _ := by simp [P.size]
  calc
    _ = ∑ i ∈ P.L, ∑ j ∈ P.L, (P.B i j ^ 2 + P.adj i j) := by
      simp only [sum_add_distrib, P.cancel, add_zero]
    _ = ∑ i ∈ P.L, (cost 0 P.T P.beta + (cost 1 P.T P.beta - cost 0 P.T P.beta)*(P.t i : ℝ)) := by
      apply sum_congr rfl
      intro i hi
      rw [P.rowCost i hi]
      rcases P.bit i hi with h|h <;> rw [h] <;> ring
    _ < _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, P.size, ← mul_sum]
      push_cast
      exact finalCost P.T (by unfold T; positivity) hu
end Cap44.State
#print axioms Cap44.State.upper
