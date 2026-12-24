import PQ50

namespace Pack50
open Finset

namespace Reflect

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {σ : Equiv.Perm I} {U V : I → G → ℤ} {W : I → I → ℤ}

/- Dual reversal matrix on columns. -/
def R (U V : I → G → ℤ) (W : I → I → ℤ) (i j : I) : ℤ :=
  1 + 7 * δ i j - (∑ a, dual W U i a * dual W U j a) -
    (∑ a, dual W V i a * dual W V j a) - ∑ t, W t i * W t j

omit [DecidableEq G] in
lemma symm (i j : I) : R U V W i j = R U V W j i := by
  simp only [R,δ,eq_comm (a:=i) (b:=j),mul_comm]

omit [DecidableEq I] [DecidableEq G] in
lemma inner (p : G → ℤ) (q : I → G → ℤ) (f : I → ℤ) :
    (∑ j, (∑ a, p a * q j a) * f j) = ∑ a, p a * ∑ j, q j a * f j := by
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [DecidableEq G] in
lemma act (U V : I → G → ℤ) (W : I → I → ℤ) (i : I) (f : I → ℤ) :
    (∑ j, R U V W i j * f j) =
      (∑ j, f j) + 7 * f i - (∑ a, dual W U i a * ∑ j, dual W U j a * f j) -
        (∑ a, dual W V i a * ∑ j, dual W V j a * f j) -
        ∑ t, W t i * ∑ j, W t j * f j := by
  simp only [R, sub_mul,add_mul,one_mul,sum_sub_distrib,sum_add_distrib]
  rw [inner,inner,inner (fun t => W t i) (fun j t => W t j)]
  simp [δ,ite_mul]

variable (D : Model σ U V W)
include D

lemma diag (i : I) : R U V W i i = 0 := by
  have sq (x : ℤ) (h : x=0 ∨ x=1) : x*x=x := by rcases h with rfl|rfl <;> decide
  have bp (a : G) := sq _ (D.pb i a)
  have bq (a : G) := sq _ (D.qb i a)
  have bw (t : I) := sq _ (D.wb t i)
  simp [R,bp,bq,bw,D.pr,D.qr,D.wc,δ]

lemma row (i : I) : ∑ j, R U V W i j = 1 := by
  have h := act U V W i (fun _ => 1)
  simp only [mul_one,D.pc,D.qc,D.wr,← sum_mul,D.pr,D.qr,D.wc,sum_const,
    card_univ,D.fi] at h
  norm_num at h
  exact h

lemma RP (i : I) (a : G) : ∑ j, R U V W i j * dual W U j a = dual W V i a := by
  rw [act U V W i (fun j => dual W U j a)]
  have h : ∑ t, W t i * U t a = 1 - dual W U i a := by unfold dual;ring
  simp [D.pc,D.pp,D.qp,D.wp,mul_sub,sum_sub_distrib,h,D.wc,D.qr,δ]
  ring

lemma RQ (i : I) (a : G) : ∑ j, R U V W i j * dual W V j a = dual W U i a := by
  rw [act U V W i (fun j => dual W V j a)]
  have h : ∑ t, W t i * V t a = 1 - dual W V i a := by unfold dual;ring
  simp [D.qc,D.qq,D.pq,D.wq,mul_sub,sum_sub_distrib,h,D.wc,D.pr,δ]
  ring

lemma RW (i t : I) : ∑ j, R U V W i j * W t j = W (σ t) i := by
  rw [act U V W i (W t)]
  have wp (a : G) : ∑ j, dual W U j a * W t j = 1 - U t a := by
    simpa only [mul_comm] using D.wp t a
  have wq (a : G) : ∑ j, dual W V j a * W t j = 1 - V t a := by
    simpa only [mul_comm] using D.wq t a
  have ww (k : I) : ∑ j, W k j * W t j =
      1 + 7 * δ t k - δ (σ t) k - ∑ a, U t a * U k a - ∑ a, V t a * V k a := by
    simpa only [mul_comm] using D.ww t k
  have cancel (Y : I → G → ℤ) (hy : ∑ a, Y t a = 1) :
      (∑ k, W k i * ∑ a, Y t a * Y k a) = 1 - ∑ a, dual W Y i a * Y t a := by
    have h (a : G) : ∑ k, Y k a * W k i = 1 - dual W Y i a := by
      unfold dual; simp [mul_comm]
    simp_rw [mul_comm (W _ i)]
    rw [inner (Y t) Y (fun k => W k i)]
    simp only [h,mul_sub,sum_sub_distrib,mul_one,hy]
    simp only [mul_comm]
  simp only [D.wr,wp,wq,ww,mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib]
  rw [cancel U (D.ur t), cancel V (D.vr t)]
  simp [D.pr,D.qr,D.wc,δ]
  ring

lemma norm (i : I) : ∑ j, R U V W i j * R U V W i j ≤ 1 := by
  rw [act U V W i (R U V W i)]
  have hp (a : G) : ∑ j, dual W U j a * R U V W i j = dual W V i a := by
    simpa only [mul_comm] using RP D i a
  have hq (a : G) : ∑ j, dual W V j a * R U V W i j = dual W U i a := by
    simpa only [mul_comm] using RQ D i a
  have hw (t : I) : ∑ j, W t j * R U V W i j = W (σ t) i := by
    simpa only [mul_comm] using RW D i t
  simp only [row D,diag D,hp,hq,hw,mul_zero,add_zero]
  have pn (a) : 0 ≤ dual W U i a := by rcases D.pb i a with h|h <;> omega
  have qn (a) : 0 ≤ dual W V i a := by rcases D.qb i a with h|h <;> omega
  have wn (t) : 0 ≤ W t i := by rcases D.wb t i with h|h <;> omega
  exact (sub_le_self _ (sum_nonneg fun t _ => mul_nonneg (wn t) (wn (σ t)))).trans
    ((sub_le_self _ (sum_nonneg fun a _ => mul_nonneg (qn a) (pn a))).trans
    (sub_le_self _ (sum_nonneg fun a _ => mul_nonneg (pn a) (qn a))))

lemma one (i : I) : ∃ j : I, ∀ k : I, R U V W i k = δ j k := by
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ k, R U V W i k ≠ 0 by rw [row D]; decide)
  have ht := norm D i
  rw [← add_sum_erase _ _ (mem_univ j)] at ht
  have hz : ∑ k ∈ univ.erase j, R U V W i k * R U V W i k = 0 := by
    have h : 0 < R U V W i j * R U V W i j := by rw [← sq]; exact sq_pos_of_ne_zero hj
    have h' : 0 ≤ ∑ k ∈ univ.erase j, R U V W i k * R U V W i k :=
      sum_nonneg fun _ _ => mul_self_nonneg _
    omega
  have hb (k : I) (hk : k ≠ j) : R U V W i k = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp hz k
      (mem_erase.mpr ⟨hk,mem_univ _⟩)
    exact mul_self_eq_zero.mp h
  refine ⟨j,fun k => ?_⟩
  by_cases h : k = j
  · subst k
    have e := row D i
    rw [sum_eq_single_of_mem j (mem_univ j) (fun k _ hk => hb k hk)] at e
    simpa [δ] using e
  simp [hb k h,δ,Ne.symm h]

end Reflect

open Reflect in
theorem Model.dualPerm {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {σ : Equiv.Perm I} {U V : I → G → ℤ} {W : I → I → ℤ} (D : Model σ U V W) :
    ∃ τ : Equiv.Perm I, (∀ i, τ i ≠ i) ∧ (∀ i, τ (τ i) = i) ∧
      (∀ i a, dual W V i a = dual W U (τ i) a) ∧ (∀ i j, W (σ i) (τ j) = W i j) := by
  choose f hf using Reflect.one D
  have rev (i : I) : f (f i) = i := by
    have h := Reflect.symm (U:=U) (V:=V) (W:=W) i (f i)
    simp [hf,δ] at h
    exact h
  refine ⟨⟨f,f,rev,rev⟩,?_,rev,?_,?_⟩
  · intro i
    simpa [hf,δ] using Reflect.diag D i
  · intro i a
    simpa [hf,δ] using (RP D i a).symm
  · intro i j
    simpa [hf,δ,D.ss] using RW D j (σ i)

end Pack50
