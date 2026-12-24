import Pay23
import Singleton23
open CWBounds Finset SmallLeave
namespace Rook
variable {C : Code} {y : Y}
open Single
set_option maxHeartbeats 3000000
lemma highN_aux (hc : IsCode 23 8 6 C) (y : Y) :
    33 * (L C y).card + 2 * A C y + iScore C y ≤ (L C y).card^2 + 282 + 2*(1-ns C y) ∧
    13 * (L C y).card + 12 * A C y + iScore C y ≤ (L C y).card^2 + 42 + 12*(1-ns C y) := by
  have e := sum_congr (s₁:=L C y) rfl fun x m => wall hc m
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_add_distrib,sum_const,smul_eq_mul] at e
  have n := cross C y (fun _ => 1)
  simp_rw [incid,mul_one] at n
  rw [n] at e
  have b : 7 * (∑ W ∈ B C y, l C y W) ≤ (∑ x ∈ L C y, q C y x) + 12 * deg C {y} := by
    unfold q
    rw [cross,show 12 * deg C {y} = ∑ _W ∈ B C y, 12 by simp [deg,B,Nat.mul_comm],
      mul_sum,← sum_add_distrib]
    apply sum_le_sum;intro W _
    generalize l C y W = t
    have : t ≤ 3 ∨ 4 ≤ t := by omega
    rcases this with g|g <;> nlinarith
  have c : 3 * (∑ W ∈ B C y, l C y W) ≤ (∑ x ∈ L C y, q C y x) + 2 * deg C {y} := by
    unfold q
    rw [cross,show 2 * deg C {y} = ∑ _W ∈ B C y, 2 by simp [deg,B,Nat.mul_comm],
      mul_sum,← sum_add_distrib]
    apply sum_le_sum;intro W _
    generalize l C y W = t
    have : t ≤ 1 ∨ 2 ≤ t := by omega
    rcases this with g|g <;> nlinarith
  have t := T1 hc y; have d := eqD hc y; have u : ns C y ≤ 1 := by unfold ns;split <;> decide
  have h1 := lin hc y;have h2 := holes hc y;simp only [pow_two]; omega
lemma highN_num (hc : IsCode 23 8 6 C) (ha : 5 ≤ A C y) :
    iScore C y ≤ 6 ∧ (7 ≤ A C y → iScore C y ≤ 2) ∧
    (A C y ≤ 8 → 2*iScore C y + 30 + 3*A C y ≤ 3*(L C y).card) := by
  have hy : deg C {y} ≠ 21 := by unfold A at ha; omega
  have b := highN_aux hc y
  rw [ns,ite_eq_right hy] at b
  have q := Single.upper hc hy
  have g := sizes hc y
  have h := iScore_le hc y
  have t := fullLimit hc y
  have u : A C y + deg C {y} = 20 := by unfold A at *;omega
  have lo : 7 ≤ (L C y).card := by omega
  have hi : (L C y).card ≤ 22 := by omega
  interval_cases (L C y).card <;> norm_num at b q <;> omega
lemma highN (hc : IsCode 23 8 6 C) (y : Y) :
    iScore C y ≤ 6 ∧ (7 ≤ A C y → iScore C y ≤ 2) := by
  by_cases h : 5 ≤ A C y
  · exact ⟨(highN_num hc h).1,(highN_num hc h).2.1⟩
  unfold A at *
  by_cases q : iScore C y = 0
  · omega
  have t := (iScore_pos hc q).2 (by omega)
  have := iScore_le hc y
  omega
lemma high2 (hc : IsCode 23 8 6 C) (y : Y) : iScore C y + 11*(F C y).card + 2*A C y ≤ (F C y).card^2 + 40 + 2* (1-ns C y) := by
  have t := (highN_aux hc y).1
  have u := sizes hc y
  have v : (L C y).card^2 + 44*(F C y).card = (F C y).card^2 + 484 := by nlinarith
  omega
lemma largea (hc : IsCode 23 8 6 C) (y : Y) (ha : 5 ≤ A C y) (hu : A C y ≤ 8) : 3*r C y + 2*iScore C y ≤ 12*A C y + 4*jPay C y := by
  have t := (highN_num hc ha).2.2 hu
  have e : r C y + (L C y).card ≤ ∑ x, D C y x := by
    have u : (L C y).card = ∑ x, if x ∈ L C y then 1 else 0 := by simp
    rw [r,u,← sum_add_distrib]
    apply sum_le_sum;intro x _
    rw [RP,swapD (x:=y) (y:=x)]
    by_cases m : x ∈ L C y
    · have h : 0 < D C y x := inL.mp m
      rw [swapD] at h
      split_ifs <;> omega
    split_ifs <;> omega
  have d := eqD hc y
  have u : ns C y ≤ 1 := by unfold ns;split <;> decide
  omega
#print axioms largea
#print axioms high2
#print axioms highN
end Rook
