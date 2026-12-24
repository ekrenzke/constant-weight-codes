import Light58
import Heavy58
import Ex58
open Finset Matrix
namespace P58.Plan.Five
variable (Z : Plan 5)

lemma cross (i j : I) (x y : ℚ) : 0 ≤ edge 4 (Z.g i j) (Z.a i j) (Z.b i j) 16 1 x y := by
  have h1 : (Z.g i j : ℚ) ≤ 1 := by exact_mod_cast Z.gg i j
  have h2 : (Z.a i j : ℚ) ≤ 6 := by exact_mod_cast amax Z i j
  let t : ℚ := Z.g i j + Z.a i j / 7
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht : 0 ≤ 13-7*t := by unfold t; linarith
  have hh := mul_nonneg ht (sq_nonneg (4*x+y))
  have hh' := mul_nonneg ht0 (sq_nonneg (5*x-2*y))
  unfold edge; norm_num; unfold t at hh hh'
  linarith only [hh,hh',mul_nonneg (Nat.cast_nonneg (α := ℚ) (Z.b i j)) (sq_nonneg (x-y))]

lemma heavy_good (hd : Z.d = ![1,1,1,1,4]) : Good Z (heavy Z) := by
  have h4 : Z.d 4 = 4 := by rw [hd]; rfl
  intro i j e x y
  by_cases hi : i = 4
  · subst i; rw [h4,d1 Z hd e.symm,mul_one]
    simp only [heavy,e,e.symm,↓reduceIte]
    have h := cross Z 4 j y x; unfold edge at *; linarith only [h]
  by_cases hj : j = 4
  · subst j; rw [h4,d1 Z hd hi,one_mul]
    simp only [heavy,hi,Ne.symm hi,↓reduceIte]; exact cross Z i 4 x y
  rw [d1 Z hd hi,d1 Z hd hj,one_mul]
  simp only [heavy,e,e.symm,hi,hj,↓reduceIte,Z.asy j i,cov,Z.gs j i]
  have h := Z.gg i j
  rcases (show Z.g i j = 0 ∨ Z.g i j = 1 by omega) with h0|h1
  · rw [h0]; apply edge_bound _ (Rpos Z (mL.mpr hi)) (Rpos Z (mL.mpr hj)) (le_refl _)
    all_goals norm_num
  · rw [h1]; apply edge_bound _ (Rpos Z (mL.mpr hi)) (Rpos Z (mL.mpr hj)) (le_refl _)
    all_goals norm_num

lemma case4 (hd : Z.d = ![1,1,1,1,4]) (hz : Z.Valid) : False := by
  have hm (i) : 0 ≤ Margin Z (heavy Z) i := by
    by_cases h : i = 4
    · subst i; rw [margin4 Z hd]
    · exact (margin1 Z hd (mL.mpr h)).1
  obtain ⟨x,hx,h,e⟩ := cert Z _ (heavy_good Z hd) (by intro i; simp [heavy]) hm hz.1
  have h4 : Z.d 4 = 4 := by rw [hd]; rfl
  have ex (i : I) (hi : i ≠ 4) : edge 4 (Z.g i 4) (Z.a i 4) (Z.b i 4) 16 1 (x i) (x 4) = 0 := by
    simpa only [heavy,hi,hi.symm,↓reduceIte,d1 Z hd hi,h4,one_mul] using e i 4 hi
  rcases Nat.eq_zero_or_pos (C Z) with hc|hc
  · have ht := balance Z
    have ha : ∀ i j, Z.a i j = 0 := by
      have hu : (∑ i, ∑ j, Z.a i j) = 0 := by omega
      intro i j; exact sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp
        ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hu i (mem_univ _)) j (mem_univ _)
    have hg4 (i : I) : Z.g i 4 = 0 := by
      by_cases hi : i = 4
      · subst i; exact Z.gd _
      have hu : (∑ i ∈ L, Z.g i 4) = 0 := by omega
      exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hu i (mL.mpr hi)
    have hg (i j : I) : Z.g i j = if i ≠ j ∧ i ≠ 4 ∧ j ≠ 4 then 1 else 0 := by
      by_cases e : i = j
      · subst j; simp [Z.gd]
      by_cases hi : i = 4
      · subst i; simp [Z.gs 4 j,hg4]
      by_cases hj : j = 4
      · subst j; simp [hg4]
      have hu : c Z i = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hc i (mL.mpr hi)
      have hv : cov Z i j = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hu j (mL.mpr hj)
      simp [cov,e] at hv; simp [e,hi,hj]; have := Z.gg i j; omega
    have ht (i : I) (hi : i ≠ 4) : 4*x i + x 4 = 0 ∧ (Z.b i 4 : ℚ)*(x i-x 4)^2 = 0 := by
      have he := ex i hi
      rw [hg4,ha] at he; norm_num [edge] at he
      have hp := sq_nonneg (4*x i + x 4)
      have hq := mul_nonneg (Nat.cast_nonneg (α := ℚ) (Z.b i 4)) (sq_nonneg (x i - x 4))
      constructor
      · apply sq_eq_zero_iff.mp; linarith only [hp,hq,he]
      · linarith only [hp,hq,he]
    refine except5 Z hd ha hg ?_ hz
    intro i; by_cases hi : i = 4
    · subst i; exact Z.bd _
    obtain ⟨hp,hq⟩ := ht i hi
    rcases mul_eq_zero.mp hq with hb|hb
    · exact_mod_cast hb
    have he := sq_eq_zero_iff.mp hb
    have h4 : x 4 = 0 := by linarith
    exfalso; apply hx; funext j; change x j = 0
    by_cases hj : j = 4
    · rw [hj,h4]
    · linarith [(ht j hj).1]
  have he (i : I) (hi : i ≠ 4) : x i = 0 := h i ((margin1 Z hd (mL.mpr hi)).2 hc)
  have hz := ex 0 (by decide)
  rw [he 0 (by decide)] at hz; norm_num [edge] at hz
  have hx4 : x 4 = 0 := by
    by_contra hn
    have hh := sq_pos_of_ne_zero hn
    have ht := mul_nonneg (show (0:ℚ) ≤ Z.g 0 4 + Z.a 0 4/7 by positivity) hh.le
    have hu := mul_nonneg (Nat.cast_nonneg (α := ℚ) (Z.b 0 4)) hh.le
    linarith only [hh,ht,hu,hz]
  apply hx; funext i
  by_cases hi : i = 4
  · subst i; exact hx4
  · exact he _ hi
end P58.Plan.Five
namespace P58.Plan
open Five

theorem small5 (Z : Plan 5) : ¬ Z.Valid := by
  intro hz
  have hp := Z.pos 0
  have h1 := Z.sorted (show (0 : I) ≤ 1 by decide)
  have h2 := Z.sorted (show (1 : I) ≤ 2 by decide)
  have h3 := Z.sorted (show (2 : I) ≤ 3 by decide)
  have h4 := Z.sorted (show (3 : I) ≤ 4 by decide)
  have ht := Z.tot; simp [Fin.sum_univ_succ] at ht
  by_cases e : Z.d 4 = 4
  · refine case4 Z ?_ hz; funext i; fin_cases i <;> norm_num <;> omega
  by_cases f : Z.d 4 = 3
  · refine case23 Z ?_ hz.1; funext i; fin_cases i <;> norm_num <;> omega
  · refine case222 Z ?_ hz.1; funext i; fin_cases i <;> norm_num <;> omega
end P58.Plan
#print axioms P58.Plan.small5
