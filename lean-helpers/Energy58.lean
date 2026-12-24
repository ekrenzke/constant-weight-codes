import Plan58
open Finset Matrix
namespace P58.Plan.Five

abbrev I := Fin 5
abbrev Cost := I → I → ℚ

def D (d : ℕ) : ℚ := 40 - 13 * (d : ℚ) + (d:ℚ)^2

def edge (p g a b : ℕ) (u v x y : ℚ) : ℚ :=
  u*x^2 + v*y^2 + 2*(p:ℚ)*x*y + ((g:ℚ) + a/7)*(x^2 + y^2 - 12*x*y) + b/8*(x-y)^2

variable (Z : Plan 5)

def Side (C : Cost) (i j : I) (x y : ℚ) : ℚ :=
  C i j*x^2 + 6*Z.S i j*x*y - (if i=j then 6*Z.S i i*x^2 else 0) +
    ((Z.g i j : ℚ) + Z.a i j/7 + Z.b i j/8)*x^2

def Margin (C : Cost) (i : I) : ℚ := D (Z.d i) - ∑ j, C i j

def Good (C : Cost) : Prop := ∀ i j, i ≠ j → ∀ x y : ℚ,
    0 ≤ edge (Z.d i * Z.d j) (Z.g i j) (Z.a i j) (Z.b i j) (C i j) (C j i) x y

theorem side_pair (C : Cost) {i j : I} (h : i ≠ j) (x y : ℚ) :
    Side Z C i j x y + Side Z C j i y x =
      edge (Z.d i * Z.d j) (Z.g i j) (Z.a i j) (Z.b i j) (C i j) (C j i) x y := by
  simp only [Side, S, of_apply, ite_eq_right h, ite_eq_right h.symm, edge, Nat.cast_mul,
    Z.gs j i, Z.asy j i, Z.bs j i]
  ring

theorem side_sum (C : Cost) {x : I → ℚ} (hx : Z.S *ᵥ x = 0) (i : I) :
    Margin Z C i*x i^2 + ∑ j, Side Z C i j (x i) (x j) = 0 := by
  have hi : ∑ j, Z.S i j * x j = 0 := congrFun hx i
  have he : (∑ j, 6*Z.S i j*x i*x j) = 0 := by
    rw [show (fun j => 6*Z.S i j*x i*x j) = fun j => (6*x i)*(Z.S i j*x j) by funext; ring,
      ← mul_sum,hi,mul_zero]
  simp only [Side, Margin, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ,
    ↓reduceIte, he, ← sum_mul]
  simp only [S, of_apply, ↓reduceIte, D, ← sum_div]
  ring

theorem cert (C : Cost) (hc : Good Z C) (h0 : ∀ i, C i i = 0) (hm : ∀ i, 0 ≤ Margin Z C i)
    (hs : Z.S.det = 0) : ∃ x : I → ℚ, x ≠ 0 ∧ (∀ i, 0 < Margin Z C i → x i = 0) ∧
      ∀ i j, i ≠ j → edge (Z.d i * Z.d j) (Z.g i j) (Z.a i j) (Z.b i j)
         (C i j) (C j i) (x i) (x j) = 0 := by
  obtain ⟨x,hx,h⟩ := exists_mulVec_eq_zero_iff.mpr hs
  let M (i : I) := Margin Z C i * x i^2
  let T (i j : I) := Side Z C i j (x i) (x j)
  have mp (i) : 0 ≤ M i := mul_nonneg (hm i) (sq_nonneg _)
  have tp (i j) : 0 ≤ T i j + T j i := by
    by_cases e : i = j
    · subst j; simp only [T, Side, h0, Z.gd, Z.ad, Z.bd, Nat.cast_zero, ↓reduceIte]; apply le_of_eq; ring
    · rw [show T i j + T j i = _ from side_pair Z C e (x i) (x j)]
      exact hc _ _ e _ _
  have ht : (∑ i, M i) + ∑ i, ∑ j, T i j = 0 := by
    rw [← sum_add_distrib]; exact sum_eq_zero fun i _ => side_sum Z C h i
  have hu : (∑ i, ∑ j, (T i j + T j i)) = 2 * ∑ i, ∑ j, T i j := by
    simp only [sum_add_distrib, two_mul]
    rw [sum_comm (f := fun i j => T j i)]
  have hp : 0 ≤ ∑ i, ∑ j, (T i j + T j i) := sum_nonneg fun i _ => sum_nonneg fun j _ => tp i j
  have hq : 0 ≤ ∑ i, M i := sum_nonneg fun i _ => mp i
  refine ⟨x,hx,?_,?_⟩
  · intro i hi
    have hv : ∑ j, M j = 0 := by linarith
    have hv' := (sum_eq_zero_iff_of_nonneg fun j _ => mp j).mp hv i (mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hv').resolve_left hi.ne')
  · intro i j hij
    have hv : (∑ i, ∑ j, (T i j + T j i)) = 0 := by linarith
    have hv' := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => tp i j).mp hv i (mem_univ _)
    rw [← side_pair Z C hij]
    exact (sum_eq_zero_iff_of_nonneg fun j _ => tp i j).mp hv' j (mem_univ _)

-- Total isolated leaves between low positions is at most six.
theorem acap : (∑ i, ∑ j, Z.a i j) ≤ 12 := by
  have := Z.bound; norm_num at this; omega

theorem arow (i : I) : (∑ j, Z.a i j) ≤ 6 := by
  let F j := ∑ k, Z.a j k
  have h : ∑ j ∈ univ.erase i, Z.a i j ≤ ∑ j ∈ univ.erase i, F j := by
    apply sum_le_sum
    intro j _
    rw [Z.asy]
    exact single_le_sum (f := Z.a j) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have he := sum_erase_add _ (Z.a i) (mem_univ i)
  rw [Z.ad, add_zero] at he
  rw [he] at h
  have h' := sum_erase_add _ F (mem_univ i)
  have : ∑ j, F j ≤ 12 := acap Z
  have h2 : (∑ j, Z.a i j) + (∑ j, Z.a i j) ≤ 12 :=
    le_trans (Nat.add_le_add_right h _) (h'.symm ▸ this : (∑ j ∈ univ.erase i, F j) + F i ≤ 12)
  omega

theorem amax (i j : I) : Z.a i j ≤ 6 :=
  le_trans (single_le_sum (f := Z.a i) (fun _ _ => Nat.zero_le _) (mem_univ _)) (arow Z i)

def Pay (w r s : ℚ) (a : ℕ) := w*s/r + 5/7 * a

theorem weighted {w r s : ℚ} (hw : 0 ≤ w) (hr : 0 < r) (hs : 0 < s) (x y : ℚ) :
    2*w*|x*y| ≤ w*s/r*x^2 + w*r/s*y^2 := by
  have h := mul_nonneg hw (sq_nonneg (s * |x| - r * |y|))
  rw [abs_mul]
  field_simp
  nlinarith only [h, show w*s^2*|x|^2 = w*s^2*x^2 by rw [sq_abs],
    show w*r^2*|y|^2 = w*r^2*y^2 by rw [sq_abs]]

theorem edge_bound {p g a t b : ℕ} {w r s : ℚ} (hw : 0 ≤ w) (hr : 0 < r) (hs : 0 < s)
    (ht : t ≤ a)
    (h1 : -(w+g) ≤ (p:ℚ) - 6*g - 6*(a-t:ℚ)/7)
    (h2 : (p:ℚ) - 6*g - 6*(a-t:ℚ)/7 ≤ w+g) (x y : ℚ) :
    0 ≤ edge p g a b (Pay w r s t) (Pay w s r t) x y := by
  have hx : 0 ≤ x^2+y^2-2*|x*y| := by
    rw [abs_mul]; nlinarith only [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]
  have hy : 0 ≤ (w+g)*|x*y| + ((p:ℚ) - 6*g - 6*(a-t:ℚ)/7)*(x*y) := by
    rcases le_total 0 (x*y) with h|h
    · rw [abs_of_nonneg h]; nlinarith only [mul_le_mul_of_nonneg_right h1 h]
    · rw [abs_of_nonpos h]; nlinarith only [mul_le_mul_of_nonpos_right h2 h]
  unfold edge Pay
  have hp : 0 ≤ (a:ℚ)-t := sub_nonneg.mpr (by exact_mod_cast ht)
  linarith only [weighted hw hr hs x y, hy, mul_nonneg (Nat.cast_nonneg g) hx,
    mul_nonneg (Nat.cast_nonneg b) (sq_nonneg (x-y)),
    mul_nonneg (Nat.cast_nonneg t) (sq_nonneg (x-y)), mul_nonneg hp (add_nonneg (sq_nonneg x) (sq_nonneg y))]

end P58.Plan.Five
