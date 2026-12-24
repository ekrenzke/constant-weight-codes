import Energy58
open Finset Matrix
namespace P58.Plan.Five
variable (Z : Plan 5)

def W (d : I → ℕ) (i j : I) : ℚ :=
  if i = j then 0 else ↑(max (d i * d j) (5 - d i * d j))

def bill (i j : I) := if Z.d i * Z.d j = 6 then 0 else Z.a i j

def light (r : I → ℚ) : Cost := fun i j => Pay (W Z.d i j) (r i) (r j) (bill Z i j)

theorem light_good {r : I → ℚ} (hr : ∀ i, 0 < r i) : Good Z (light Z r) := by
  intro i j e x y
  have hs : W Z.d j i = W Z.d i j := by simp [W, e, e.symm, Nat.mul_comm]
  have ht : bill Z j i = bill Z i j := by simp [bill, Z.asy j i, Nat.mul_comm]
  unfold light
  rw [hs,ht]
  have hgj : (Z.g i j : ℚ) ≤ 1 := by exact_mod_cast Z.gg i j
  have ha : (Z.a i j : ℚ) ≤ 6 := by exact_mod_cast amax Z i j
  have hg0 := Nat.cast_nonneg (α := ℚ) (Z.g i j)
  have ha0 := Nat.cast_nonneg (α := ℚ) (Z.a i j)
  have hw : (↑(Z.d i * Z.d j) : ℚ) ≤ W Z.d i j := by
    unfold W; rw [ite_eq_right e]; exact_mod_cast le_max_left _ _
  have hw' : (5:ℚ) ≤ W Z.d i j + ↑(Z.d i * Z.d j) := by
    unfold W; rw [ite_eq_right e]; exact_mod_cast (show 5 ≤ max (Z.d i * Z.d j) (5 - Z.d i * Z.d j) + Z.d i * Z.d j by omega)
  refine edge_bound ((Nat.cast_nonneg _).trans hw) (hr i) (hr j) ?_ ?_ ?_ x y
  · unfold bill; split <;> omega
  · unfold bill; split
    · rename_i hp; rw [hp] at hw ⊢; norm_num at hw ⊢; linarith
    · linarith
  · unfold bill; split <;> linarith

def due (i : I) := ∑ j, bill Z i j

theorem due6 (i : I) : due Z i ≤ 6 := by
  apply le_trans _ (arow Z i)
  apply sum_le_sum; intro j _; unfold bill; split <;> omega

theorem light_pd (r : I → ℚ) (hr : ∀ i, 0 < r i)
    (hm : ∀ i, (∑ j, W Z.d i j*r j) < (D (Z.d i) - 5/7 * due Z i)*r i)
    (hs : Z.S.det = 0) : False := by
  have h0 : ∀ i, light Z r i i = 0 := by
    intro i; simp [light,W,bill,Z.ad,Pay]
  have hpos : ∀ i, 0 < Margin Z (light Z r) i := by
    intro i
    simp only [Margin, light, Pay, sum_add_distrib, ← sum_div, ← mul_sum]
    have h := hm i
    simp only [due, Nat.cast_sum] at h
    exact sub_pos.mpr (by linarith only [(div_lt_iff₀ (hr i)).mpr h])
  obtain ⟨x,hx,h,_⟩ := cert Z _ (light_good Z hr) h0 (fun i => (hpos i).le) hs
  exact hx (funext fun i => h i (hpos i))

set_option maxHeartbeats 1000000

theorem case222 (hd : Z.d = ![1,1,2,2,2]) (hs : Z.S.det = 0) : False := by
  let r : I → ℚ := ![2,2,3,3,3]
  refine light_pd Z r (by intro i; fin_cases i <;> norm_num [r]) ?_ hs
  intro i
  have h : (due Z i : ℚ) ≤ 6 := by exact_mod_cast due6 Z i
  rw [hd]
  fin_cases i <;> norm_num [Fin.sum_univ_succ,r,D,W] at h ⊢ <;> replace h := Nat.cast_le (α := ℚ) |>.mpr h <;> norm_num only [Nat.cast_ofNat] at h <;> linarith

theorem case23 (hd : Z.d = ![1,1,1,2,3]) (hs : Z.S.det = 0) : False := by
  let t : ℚ := due Z 3
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht : t ≤ 6 := by unfold t; exact_mod_cast due6 Z 3
  have ht4 : t + due Z 4 ≤ 6 := by
    suffices due Z 3 + due Z 4 ≤ 6 by unfold t; exact_mod_cast this
    have h := acap Z
    simp [due,bill,hd,Fin.sum_univ_succ,Z.ad] at *
    have := Z.asy 3 0; have := Z.asy 3 1; have := Z.asy 3 2
    have := Z.asy 4 0; have := Z.asy 4 1; have := Z.asy 4 2
    omega
  let r : I → ℚ := ![18,18,18,30+2*t,60-3*t]
  refine light_pd Z r (by intro i; fin_cases i <;> norm_num [r] <;> linarith) ?_ hs
  intro i
  have h : (due Z i : ℚ) ≤ 6 := by exact_mod_cast due6 Z i
  rw [hd]
  have h3 : (due Z 3 : ℚ) = t := rfl
  fin_cases i <;> norm_num [Fin.sum_univ_succ,r,D,W] at h ⊢ <;> replace h := Nat.cast_le (α := ℚ) |>.mpr h <;> norm_num only [Nat.cast_ofNat] at h <;>
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht), mul_nonneg (show 0 ≤ 60-3*t by linarith) (sub_nonneg.mpr ht4)]
end P58.Plan.Five
