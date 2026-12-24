import Charge25
import Hole25
import Open25

open Finset CWBounds
namespace Shell25.Charge
variable {C : Fam} (hc : IsCode 25 6 10 C)
include hc

theorem charge : (∑ B ∈ holes C, loss C B) ≤ 4 * ∑ S ∈ mids C, h C S := by
  suffices ((∑ B ∈ holes C, loss C B : ℤ) : ℚ) ≤ (4:ℚ) * ↑(∑ S ∈ mids C, h C S) by exact_mod_cast this
  rw [Int.cast_sum,Int.cast_sum,mul_sum]
  calc
    _ ≤ ∑ B ∈ holes C, ∑ S ∈ midB C B, (h C S : ℚ) * pay C B := by
      refine sum_le_sum fun B hb => ?_
      rw [← sum_mul,← Int.cast_sum,← k]
      by_cases hz : k C B = 0
      · have := holeZ hc hb hz
        rw [hz,Int.cast_zero,zero_mul]
        exact_mod_cast (by unfold loss; omega : loss C B ≤ 0)
      · rw [pay,mul_div_cancel₀ _ (by exact_mod_cast hz : (k C B : ℚ) ≠ 0)]
    _ = ∑ S ∈ mids C, (h C S : ℚ) * ∑ B ∈ holes C with B ⊆ S, pay C B := by
      simp only [midB,sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
    _ ≤ _ := by
      refine sum_le_sum fun S hs => ?_
      by_cases hz : t C S = 0
      · rw [show h C S = 1 by simp [h,hz], Int.cast_one,one_mul,mul_one]
        rw [sumDown _ _ _ (fun x hx => gap hc hs hz (erase_subset _ _) (by rw [card_erase_of_mem hx,sizeS hs]))
          (fun B hb => by rw [sizeS hs,(mem_powersetCard.mp (mem_filter.mp hb).1).2])]
        exact perZero (fun sub hU => ntop hc hs hz sub hU) (fun hu ho hp => openU hc hu ho hp) hs hz
      · simp [h,hz]

theorem rev (f : W → ℤ) : (∑ B ∈ holes C, ∑ S ∈ midB C B, f S) =
    ∑ S ∈ mids C, (11-2*t C S)*f S := by
  simp only [midB,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S hs => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,holeS hc hs]

theorem topSmall (U : W) (hu : U ∈ tops C) : (∑ S ∈ midU C U, e C S) ≤ D C U := by
  have hp := defNonneg hc hu
  have h2 : 2 * ∑ S ∈ midU C U, e C S ≤ D C U + 1 := by
    rw [D,sub_add_cancel,mul_sum]
    refine sum_le_sum fun S hs => ?_
    have := tle hc (mem_filter.mp hs).1
    unfold e; split <;> omega
  omega

theorem stop (hm : C.card = 19037) : False := by
  have h1 := charge hc
  unfold loss at h1
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum] at h1
  have h2 := holeBig hc
  have h3 := defBudget hc hm
  have h4 := topSum hc
  have h5 := tsum hc
  have h6 := midNum hc
  have h7 := holeNum hc
  have h8 := sum_le_sum (topSmall hc)
  rw [← topE hc] at h8
  have h9 : (∑ S ∈ mids C, (80*h C S + 20*((11-2*t C S)*g C S) + 80*((11-2*t C S)*e C S))) ≤
      ∑ S ∈ mids C, (16*(5-t C S)+11*(t C S*(5-t C S))+900*(t C S * e C S)) := by
    refine sum_le_sum fun S hs => ?_
    have hu := tle hc hs
    have hl : 0 ≤ t C S := Int.natCast_nonneg _
    unfold h g e
    generalize t C S = x at *
    interval_cases x <;> norm_num
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at h9
  rw [←rev hc (g C),←rev hc (e C)] at h9
  change 80*_ + 20*(∑ B ∈ holes C, l C B) + 80*(∑ B ∈ holes C, E C B) ≤ _ at h9
  omega
end Shell25.Charge

theorem solution : CWBounds.UpperBound 25 6 10 19036 := by
  intro C hc
  by_contra! h
  obtain ⟨A,ha,hm⟩ := Finset.exists_subset_card_eq (show 19037 ≤ C.card by omega)
  exact Shell25.Charge.stop (C := A) ⟨fun X hx => hc.1 X (ha hx),fun X hx Y hy => hc.2 X (ha hx) Y (ha hy)⟩ hm

#print axioms solution
