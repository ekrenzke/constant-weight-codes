import Base50

namespace Pack50
open Finset
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

def dual (W : I → I → ℤ) (U : I → G → ℤ) (j : I) (a : G) := 1 - ∑ i, W i j * U i a

namespace Model
variable {σ : Equiv.Perm I} {U V : I → G → ℤ} {W : I → I → ℤ}
    (D : Model σ U V W)
private theorem binary_sq {x : ℤ} (h : x = 0 ∨ x = 1) : x*x = x := by
  rcases h with rfl|rfl <;> simp

include D

theorem vb (i : I) (a : G) : V i a = 0 ∨ V i a = 1 := by
  rw [D.mv]; exact D.ub ..

theorem vr (i : I) : ∑ a, V i a = 1 := by simp_rw [D.mv, D.ur]

theorem vv (a b : G) : ∑ i, V i a * V i b = 6 * δ a b := by
  simp_rw [D.mv]
  rw [Equiv.sum_comp σ (fun i => U i a * U i b), D.uu]

theorem vu (a b : G) : ∑ i, V i a * U i b = 1 - δ a b := by
  simp_rw [mul_comm (V _ _), D.uv]
  simp [δ, eq_comm]

private theorem flipUV : Model σ V U W where
  fi := D.fi
  gx := D.gx
  sn := D.sn
  ss := D.ss
  mv := by intros; rw [D.mv, D.ss]
  ur := D.vr
  uu := D.vv
  uv := D.vu
  ww := by intros; rw [D.ww]; ring
  ub := D.vb
  wb := D.wb

theorem uc (a : G) : ∑ i, U i a = 6 := by
  have h := D.uu a a
  simp_rw [binary_sq (D.ub _ _)] at h
  simpa [δ] using h

theorem vc (a : G) : ∑ i, V i a = 6 := D.flipUV.uc a

theorem wr (i : I) : ∑ a, W i a = 6 := by
  have h := D.ww i i
  simp_rw [binary_sq (D.wb _ _), binary_sq (D.ub _ _), binary_sq (D.vb _ _), D.ur, D.vr] at h
  simpa [δ, D.sn] using h

private theorem wwSum (i : I) : ∑ j, ∑ t, W i t * W j t = 36 := by
  have hu : ∑ j, ∑ a, U i a * U j a = 6 := by
    rw [sum_comm]; simp_rw [← mul_sum, D.uc, ← sum_mul, D.ur]; norm_num
  have hv : ∑ j, ∑ a, V i a * V j a = 6 := by
    rw [sum_comm]; simp_rw [← mul_sum, D.vc, ← sum_mul, D.vr]; norm_num
  simp_rw [D.ww, sum_sub_distrib, sum_add_distrib, hu, hv, ← mul_sum]
  simp [δ, D.fi]

theorem wc (a : I) : ∑ i, W i a = 6 := by
  have h1 : ∑ t, ∑ i, W i t = 42 * 6 := by
    rw [sum_comm]; simp [D.wr, D.fi]
  have h2 : ∑ t, (∑ i, W i t) * (∑ i, W i t) = 42 * 36 := by
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := univ) (t := univ) (f := fun t j => W _ t * W j t), D.wwSum]
    simp [D.fi]
  have hz : ∑ t, ((∑ i, W i t) - 6)^2 = 0 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sq (∑ i, W i _), h2,
      ← sum_mul, ← mul_sum, h1]
    norm_num [D.fi]
  have ha := (sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg _)).mp hz a (mem_univ a)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha)

theorem pr (i : I) : ∑ a, dual W U i a = 1 := by
  unfold dual
  rw [sum_sub_distrib, sum_comm (f := fun a j => W j i * U j a)]
  simp_rw [← mul_sum, D.ur, mul_one, D.wc]
  norm_num [D.gx]

theorem qr (i : I) : ∑ a, dual W V i a = 1 := D.flipUV.pr i

theorem pc (a : G) : ∑ i, dual W U i a = 6 := by
  unfold dual
  rw [sum_sub_distrib, sum_comm (f := fun i j => W j i * U j a)]
  simp_rw [← sum_mul, D.wr, ← mul_sum, D.uc]
  norm_num [D.fi]

theorem qc (a : G) : ∑ i, dual W V i a = 6 := D.flipUV.pc a

theorem wp (i : I) (a : G) : ∑ j, W i j * dual W U j a = 1 - U i a := by
  have hu : ∑ j, (∑ b, U i b * U j b) * U j a = 6 * U i a := by
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, D.uu]
    simp [δ, mul_comm]
  have hv : ∑ j, (∑ b, V i b * V j b) * U j a = 1 - V i a := by
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, D.vu, mul_sub, mul_one, sum_sub_distrib, D.vr]
    simp [δ]
  have h : ∑ j, (∑ t, W i t * W j t) * U j a = 5 + U i a := by
    simp_rw [D.ww, sub_mul, add_mul, one_mul, sum_sub_distrib, sum_add_distrib,
      hu, hv, D.uc, mul_assoc, ← mul_sum]
    simp [δ, ← D.mv]; ring
  unfold dual
  simp_rw [mul_sub, mul_one, sum_sub_distrib, D.wr, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, h]
  ring

theorem wq (i : I) (a : G) : ∑ j, W i j * dual W V j a = 1 - V i a := D.flipUV.wp i a

private theorem pdual (X : I → G → ℤ) (hx : ∀ b, ∑ j, dual W X j b = 6)
    (hw : ∀ i b, ∑ j, W i j * dual W X j b = 1 - X i b) (a b : G) :
    ∑ j, dual W U j a * dual W X j b = ∑ i, U i a * X i b := by
  have hd (j : I) : dual W U j a = 1 - ∑ i, U i a * W i j := by
    simp [dual, mul_comm]
  simp_rw [hd, sub_mul, one_mul, sum_sub_distrib, hx, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, hw, mul_sub, mul_one, sum_sub_distrib, D.uc]
  ring

theorem pp (a b : G) : ∑ i, dual W U i a * dual W U i b = 6 * δ a b := by
  rw [D.pdual U D.pc D.wp, D.uu]

theorem qq (a b : G) : ∑ i, dual W V i a * dual W V i b = 6 * δ a b := D.flipUV.pp a b

theorem pq (a b : G) : ∑ i, dual W U i a * dual W V i b = 1 - δ a b := by
  rw [D.pdual V D.qc D.wq, D.uv]

theorem qp (a b : G) : ∑ i, dual W V i a * dual W U i b = 1 - δ a b := D.flipUV.pq a b

theorem pb (i : I) (a : G) : dual W U i a = 0 ∨ dual W U i a = 1 := by
  have hn (x : ℤ) : 0 ≤ x*x - x := by
    by_cases h : x ≤ 0 <;> nlinarith
  have hz : ∑ j, (dual W U j a * dual W U j a - dual W U j a) = 0 := by
    rw [sum_sub_distrib, D.pp, D.pc]; simp [δ]
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => hn _)).mp hz i (mem_univ i)
  rw [← mul_sub_one, mul_eq_zero, sub_eq_zero] at hi
  exact hi

theorem qb (i : I) (a : G) : dual W V i a = 0 ∨ dual W V i a = 1 := D.flipUV.pb i a

end Model
end Pack50
