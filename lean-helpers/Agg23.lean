import Pay23
open CWBounds Finset SmallLeave
namespace Rook
variable {C : Code}

theorem ss23 (C : Code) :
    (∑ x, ∑ y, (1-ns C x)*(1-ns C y)*I C x y) ≤ ∑ x, iScore C x := by
  rw [← I_sum, sum_comm]
  unfold income
  refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
  unfold ns; split_ifs <;> simp

private lemma sent23 (hc : IsCode 23 8 6 C)
    (hk : ∀ x, deg C {x} = 21 → (L C x).card ≤ 3) (x : Y) :
    2*(1-ns C x) ≤ ∑ y, RP C x y := by
  by_cases e : deg C {x} = 21
  · by_contra! t
    have b := hk x e
    have u : (∑ y ∈ L C x, D C x y) ≤ ∑ y ∈ L C x, (1 + RP C x y) := by
      apply sum_le_sum
      intro y _
      have := single_le_sum (f:=RP C x) (fun _ _ => Nat.zero_le _) (mem_univ y)
      simp only [RP,e,ite_true] at this ⊢
      simp only [RP,e,ite_true] at t
      omega
    rw [LsumD,eqD hc,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at u
    have : (∑ y ∈ L C x, RP C x y) ≤ ∑ y, RP C x y := sum_le_sum_of_subset (subset_univ _)
    omega
  simp [ns,e]

private lemma twoJ23 (C : Code) :
    2*(∑ y, jPay C y) ≤ (∑ y, iScore C y) + ∑ x, ∑ y, (1-ns C x)*(1-ns C y)*I C x y := by
  have es (x y : Y) : I C x y = I C y x := by
    unfold I; rw [inter_comm]; simp_rw [swapU (x:=x) (y:=y)]
  have h (x y : Y) : (if deg C {x} = 21 then I C x y else 0) +
      (if deg C {y} = 21 then I C y x else 0) ≤ I C x y + (1-ns C x)*(1-ns C y)*I C x y := by
    rw [es y x]; unfold ns; split_ifs <;> simp
  have u := sum_le_sum (s:=univ) fun y _ => sum_le_sum (s:=univ) fun x _ => h x y
  simp only [sum_add_distrib] at u
  rw [sum_comm (f:=fun y x => if deg C {y} = 21 then I C y x else 0),← two_mul] at u
  rw [← I_sum, sum_comm (f:=fun x y => (1-ns C x)*(1-ns C y)*I C x y)]
  exact u

theorem agg23 (hc : IsCode 23 8 6 C) (hk : ∀ x, deg C {x} = 21 → (L C x).card ≤ 3)
    (hr : ∀ y, deg C {y} ≠ 21 → 3*r C y + 2*iScore C y ≤ 12*A C y + 4*jPay C y) :
    6*(∑ x, (1-ns C x))+2*(∑ x, ∑ y, (1-ns C x)*(1-ns C y)*I C x y) ≤
      12*(∑ x, A C x)+3*(∑ x, ∑ y, (1-ns C x)*(1-ns C y)*RP C x y) := by
  have recv (y : Y) : 3*r C y + 2*iScore C y + 4*(∑ x, (1-ns C x)*(1-ns C y)*I C x y) ≤
      12*A C y + 4*jPay C y + 3*(∑ x, (1-ns C x)*(1-ns C y)*RP C x y) := by
    by_cases h : deg C {y} = 21
    · have e : iScore C y = 0 := by have := iScore_lim hc y;omega
      have b (x : Y) : (1-ns C x)*(1-ns C y)*I C x y = (if deg C {x} = 21 then I C x y else 0) := by
        by_cases g : deg C {x} = 21 <;> simp [ns,g,h]
      have c (x : Y) : (1-ns C x)*(1-ns C y)*RP C x y = RP C x y := by
        by_cases g : deg C {x} = 21 <;> simp [ns,g,h,RP]
      simp only [b,c,e]
      change 3*r C y + 2*0 + 4*jPay C y ≤ 12*A C y + 4*jPay C y + 3*r C y
      omega
    simpa [ns,h] using hr y h
  have u := sum_le_sum (s:=univ) fun y _ => recv y
  simp only [sum_add_distrib,← mul_sum] at u
  rw [sum_comm (f:=fun y x => (1-ns C x)*(1-ns C y)*I C x y),
      sum_comm (f:=fun y x => (1-ns C x)*(1-ns C y)*RP C x y)] at u
  have v : 2*(∑ x, (1-ns C x)) ≤ ∑ y, r C y := by
    unfold r; rw [mul_sum,sum_comm]; exact sum_le_sum fun x _ => sent23 hc hk x
  have := twoJ23 C
  omega
end Rook
#print axioms Rook.agg23
#print axioms Rook.ss23
