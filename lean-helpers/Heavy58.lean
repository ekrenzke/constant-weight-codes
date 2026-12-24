import Energy58
open Finset Matrix
namespace P58.Plan.Five
variable (Z : Plan 5)

def L : Finset I := univ.erase 4
lemma mL {i : I} : i ∈ L ↔ i ≠ 4 := by simp [L]
lemma splitL {M : Type} [AddCommMonoid M] (f : I → M) : (∑ i, f i) = (∑ i ∈ L, f i) + f 4 :=
  (sum_erase_add _ f (mem_univ 4)).symm

def cov (i j : I) : ℕ := if i = j then 0 else 1 - Z.g i j
def c (i : I) := ∑ j ∈ L, cov Z i j
def C := ∑ i ∈ L, c Z i
def r (i : I) := ∑ j ∈ L, Z.a i j
def R (i : I) : ℚ := 100 + 5 * (r Z i : ℚ) - 14 * c Z i

theorem cov_le (i j : I) : cov Z i j ≤ 1 := by unfold cov; split <;> omega
theorem c_le {i : I} (hi : i ∈ L) : c Z i ≤ 3 := by
  calc
    c Z i = ∑ j ∈ L.erase i, cov Z i j := by
      have h := sum_erase_add _ (cov Z i) hi; simp [cov] at h; exact h.symm
    _ ≤ ∑ _j ∈ L.erase i, 1 := sum_le_sum fun j _ => cov_le Z i j
    _ = 3 := by simp [card_erase_of_mem hi,show L.card = 4 by decide]

theorem Rpos {i : I} (hi : i ∈ L) : 0 < R Z i := by
  have : (c Z i : ℚ) ≤ 3 := by exact_mod_cast c_le Z hi
  unfold R; linarith [Nat.cast_nonneg (α := ℚ) (r Z i)]

theorem r_le (i : I) : r Z i ≤ 6 := by
  have h := arow Z i; rw [splitL] at h; exact le_trans (Nat.le_add_right ..) h

theorem balance : 2 * C Z = (∑ i, ∑ j, Z.a i j) + 4 * (∑ i ∈ L, Z.g i 4) := by
  have h := Z.count
  simp only [sum_add_distrib,← mul_sum] at h
  have ht : (∑ i, ∑ j, Z.g i j) = (∑ i ∈ L, ∑ j ∈ L, Z.g i j) + 2 * (∑ i ∈ L, Z.g i 4) := by
    rw [splitL]
    simp_rw [splitL (Z.g _), Z.gd, Z.gs 4, sum_add_distrib]; ring
  have hu : C Z + (∑ i ∈ L, ∑ j ∈ L, Z.g i j) = 12 := by
    unfold C c; rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ L, 3 := by
        apply sum_congr rfl; intro i hi; rw [← sum_add_distrib]
        calc
          _ = ∑ j ∈ L, (if i = j then 0 else 1) := by
            apply sum_congr rfl; intro j _; unfold cov; split
            · subst j; simp [Z.gd]
            · have := Z.gg i j; omega
          _ = 3 := by
            rw [← sum_erase_add _ _ hi]; simp
            have h : (∑ j ∈ L.erase i, if i = j then 0 else 1) = ∑ _j ∈ L.erase i, 1 := by
              apply sum_congr rfl; intro j hj; simp [(mem_erase.mp hj).1.symm]
            rw [h]; simp [card_erase_of_mem hi,show L.card = 4 by decide]
      _ = 12 := by decide
  omega

theorem rsum : (∑ i ∈ L, r Z i) ≤ 2 * C Z ∧ (∑ i ∈ L, r Z i) ≤ 12 := by
  have h : (∑ i ∈ L, r Z i) ≤ (∑ i, ∑ j, Z.a i j) := by
    rw [splitL (fun i => ∑ j, Z.a i j)]
    apply le_trans _ (Nat.le_add_right ..); apply sum_le_sum; intro i _
    rw [splitL]; exact Nat.le_add_right ..
  exact ⟨by have := balance Z; omega,h.trans (acap Z)⟩

lemma calc_pos (C A r c y : ℚ) (hC : 0 < C) (ha : A ≤ 2*C) (ha' : A ≤ 12)
    (hr : 0 ≤ r) (hr' : r ≤ 6) (hra : r ≤ C) (hc : c = 0 ∨ c = 1 ∨ 2 ≤ c)
    (hy : y ≤ 3*c) (hy' : y ≤ C-c) :
    4*(400+5*A-14*C) - 3*(100*c-14*y) < (16-5/7*r)*(100+5*r-14*c) := by
  have h := mul_nonneg hr (sub_nonneg.mpr hr')
  rcases hc with h0|h1|h2
  · subst c
    by_cases e : r ≤ 4
    · nlinarith [mul_nonneg hr (sub_nonneg.mpr e)]
    · nlinarith
  · subst c; nlinarith
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr h2)]

theorem ri {i : I} (hi : i ∈ L) : r Z i ≤ C Z := by
  have he := sum_erase_add _ (Z.a i) hi
  rw [Z.ad, add_zero] at he
  have h : r Z i ≤ ∑ j ∈ L.erase i, r Z j := by
    unfold r; rw [← he]; apply sum_le_sum; intro j _; rw [Z.asy]
    exact single_le_sum (f := Z.a j) (fun _ _ => Nat.zero_le _) hi
  have := sum_erase_add _ (r Z) hi
  have := (rsum Z).1
  omega

def heavy : Cost := fun i j => if i = j then 0 else if i = 4 then 1 else if j = 4 then 16 else
    (4 - 3 * (cov Z i j : ℚ))*R Z j / R Z i + 5/7 * Z.a i j

lemma d1 (hd : Z.d = ![1,1,1,1,4]) {i : I} (hi : i ≠ 4) : Z.d i = 1 := by
  rw [hd]; fin_cases i <;> first | rfl | contradiction

lemma margin4 (hd : Z.d = ![1,1,1,1,4]) : Margin Z (heavy Z) 4 = 0 := by
  norm_num [Margin,heavy,hd,D,Fin.sum_univ_succ]

lemma margin1 (hd : Z.d = ![1,1,1,1,4]) {i : I} (hi : i ∈ L) :
    0 ≤ Margin Z (heavy Z) i ∧ (0 < C Z → 0 < Margin Z (heavy Z) i) := by
  have ne := mL.mp hi
  let y := ∑ j ∈ L, cov Z i j * c Z j
  have hy : y ≤ 3*c Z i := by
    unfold y c at *
    rw [mul_sum]; apply sum_le_sum; intro j hj
    exact le_trans (Nat.mul_le_mul_left _ (c_le Z hj)) (le_of_eq (mul_comm ..))
  have hy' : y + c Z i ≤ C Z := by
    unfold C y; rw [← sum_erase_add _ (c Z) hi, ← sum_erase_add _ _ hi]
    simp only [cov,↓reduceIte,zero_mul,add_zero]; apply Nat.add_le_add_right; apply sum_le_sum
    intro j _; exact (Nat.mul_le_mul_right _ (cov_le Z i j)).trans (one_mul _).le
  let T := ∑ j ∈ L, (4 - 3 * (cov Z i j : ℚ))*R Z j
  have e : (∑ j, heavy Z i j) = T / R Z i - 4 + 5/7 * r Z i + 16 := by
    rw [splitL, show heavy Z i 4 = 16 by simp [heavy,ne]]
    congr 1
    rw [← sum_erase_add _ _ hi]
    simp only [heavy,ne,↓reduceIte, add_zero]
    have ha : (∑ j ∈ L.erase i, Z.a i j) = r Z i := by
      have h := sum_erase_add _ (Z.a i) hi; rw [Z.ad,add_zero] at h; exact h
    have he : (∑ j ∈ L.erase i, (4 - 3 * (cov Z i j : ℚ))*R Z j) + 4*R Z i = T := by
      unfold T; rw [← sum_erase_add _ _ hi]; simp [cov]
    calc
      _ = ∑ j ∈ L.erase i, ((4-3*(cov Z i j : ℚ))*R Z j/R Z i + 5/7 * Z.a i j) := by
        apply sum_congr rfl; intro j hj
        simp [(mem_erase.mp hj).1.symm, mL.mp (mem_erase.mp hj).2]
      _ = _ := by
        rw [sum_add_distrib,←sum_div,←mul_sum,←Nat.cast_sum,ha,←he]
        have hh := (Rpos Z hi).ne'; field_simp; ring
  have hu : 100 * (c Z i : ℚ) - 14*y ≤ ∑ j ∈ L, (cov Z i j : ℚ)*R Z j := by
    rw [show c Z i = ∑ j ∈ L, cov Z i j by rfl]; simp only [y,Nat.cast_sum,Nat.cast_mul,mul_sum,← sum_sub_distrib]
    apply sum_le_sum; intro j _; unfold R
    nlinarith [Nat.cast_nonneg (α := ℚ) (cov Z i j * r Z j),
      mul_nonneg (Nat.cast_nonneg (α := ℚ) (cov Z i j)) (Nat.cast_nonneg (r Z j))]
  have hu' : T ≤ 4*(400+5*(∑ j ∈ L, r Z j : ℕ)-14*(C Z : ℚ)) - 3*(100*(c Z i : ℚ)-14*y) := by
    have he : (∑ j ∈ L, R Z j) = 400+5*(∑ j ∈ L, r Z j : ℕ)-14*(C Z : ℚ) := by
      simp [R,C,sum_sub_distrib,sum_add_distrib,←mul_sum,show L.card = 4 by decide]; ring
    unfold T; simp only [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]; linarith
  rw [Margin,d1 Z hd ne,e,show D 1 = 28 by norm_num [D]]
  suffices H : T ≤ (16-5/7*(r Z i : ℚ))*R Z i ∧
      (0 < C Z → T < (16-5/7*(r Z i : ℚ))*R Z i) from
    ⟨by linarith only [(div_le_iff₀ (Rpos Z hi)).mpr H.1],fun h => by
      linarith only [(div_lt_iff₀ (Rpos Z hi)).mpr (H.2 h)]⟩
  rcases Nat.eq_zero_or_pos (C Z) with hc|hc
  · have hr := ri Z hi; have ha := (rsum Z).1
    have hr0 : r Z i = 0 := by omega
    have ha0 : (∑ j ∈ L, r Z j) = 0 := by omega
    have hy0 : y = 0 := by omega
    have hi0 : c Z i = 0 := by omega
    rw [ha0, hc,hy0,hi0] at hu'; norm_num at hu'
    exact ⟨by norm_num [R,hr0,hi0]; linarith, by omega⟩
  have hp : T < _ := lt_of_le_of_lt hu' (calc_pos _ _ (r Z i) _ _ (by exact_mod_cast hc)
    (by exact_mod_cast (rsum Z).1) (by exact_mod_cast (rsum Z).2) (by positivity)
    (by exact_mod_cast r_le Z i) (by exact_mod_cast ri Z hi)
    (by exact_mod_cast (show c Z i = 0 ∨ c Z i = 1 ∨ 2 ≤ c Z i by omega))
    (by exact_mod_cast hy) (by rw [le_sub_iff_add_le]; exact_mod_cast hy'))
  exact ⟨hp.le, fun _ => hp⟩
end P58.Plan.Five
