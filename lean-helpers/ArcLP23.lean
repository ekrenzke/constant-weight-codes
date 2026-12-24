import ArcMask23

namespace Rook
open Finset

/-- Score of an arc mask in a dual covering certificate. -/
def lpScore (a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (t,c)::cs => (if t &&& a == t then c else 0) + lpScore a cs

def lpCost (cap : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (t,c)::cs => c * cap t + lpCost cap cs

def lpCheck (arcs : List ℕ) (cap : ℕ → ℕ) (U scale : ℕ) (coeff : List (ℕ × ℕ)) : Bool :=
  decide (lpCost cap coeff < scale * (U+1)) &&
  arcs.all fun a => decide (scale ≤ lpScore a coeff)

lemma lpCost_bound {cap : ℕ → ℕ} {C : Code}
    (hcap : ∀ t : ℕ, (C.filter fun w => t &&& mask w = t).card ≤ cap t)
    (coeff : List (ℕ × ℕ)) :
    (∑ w ∈ C, lpScore (mask w) coeff) ≤ lpCost cap coeff := by
  induction coeff with
  | nil => simp [lpScore, lpCost]
  | cons tc cs ih =>
    obtain ⟨t,c⟩ := tc
    simp only [lpScore,lpCost,beq_iff_eq,sum_add_distrib]
    refine Nat.add_le_add ?_ ih
    rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (hcap _)

theorem lpSound {arcs : List ℕ} {cap : ℕ → ℕ} {U scale : ℕ} {coeff : List (ℕ × ℕ)} {C : Code}
    (hc : ∀ w ∈ C, mask w ∈ arcs)
    (hcap : ∀ t : ℕ, (C.filter fun w => t &&& mask w = t).card ≤ cap t)
    (chk : lpCheck arcs cap U scale coeff = true) : C.card ≤ U := by
  simp only [lpCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
  have lo : (∑ _w ∈ C, scale) ≤ ∑ w ∈ C, lpScore (mask w) coeff :=
    sum_le_sum fun w hw => chk.2 _ (hc w hw)
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at lo
  have lt := lt_of_le_of_lt (le_trans lo (lpCost_bound hcap coeff)) chk.1
  by_contra! hn
  exact lt.not_ge (Nat.mul_le_mul_left scale hn)

end Rook
