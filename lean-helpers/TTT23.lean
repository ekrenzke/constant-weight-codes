import Bound23
open CWBounds Finset SmallLeave
namespace Rook
set_option maxHeartbeats 1000000
namespace Mono
variable {C : Code} {x y z : Y}
lemma twice (hc : IsCode 23 8 6 C) (x y : Y) : (∑ z, U C x y z) + (if x = y then 1 else 0) = 1 + 4 * D C x y := by
  by_cases e : x = y
  · subst y; simp [D,U]
  · simp [e,totalU hc e]
lemma row (hc : IsCode 23 8 6 C) (x : Y) : (∑ y, ∑ z, U C x y z) + 20 * deg C {x} = 462 := by
  have b := sum_congr (s₁:=univ) rfl fun y _ => twice hc x y
  simp [sum_add_distrib, ←mul_sum] at b
  have := totalD hc x; omega
lemma gross (hc : IsCode 23 8 6 C) (q : C.card = 78) : (∑ x, ∑ y, ∑ z, U C x y z) = 1266 := by
  have s := SmallLeave.count hc (A:=∅) (h:=0) (by simp)
  simp only [sdiff_empty,insert_empty_eq,show deg C ∅ = C.card by simp [deg]] at s
  have b := sum_congr (s₁:=univ) rfl fun x _ => row hc x
  rw [sum_add_distrib,←mul_sum,s,q,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at b;omega

def pair (C : Code) (s : Y → ℕ) (x y z : Y) := s x * s y * U C x y z
def pt (C : Code) (s : Y → ℕ) (x y z : Y) := s x * U C x y z
lemma diagonal (hc : IsCode 23 8 6 C) (s : Y → ℕ) (hs : ∀ x, s x ≤ 1) :
    (∑ x, ∑ y, ∑ z, pair C s x y z) + (∑ x, s x) =
      (∑ x, s x)^2 + 4*(∑ x, ∑ y, s x * s y * D C x y) := by
    have b := sum_congr (s₁:=univ) rfl fun x _ => sum_congr (s₁:=univ) rfl fun y _ => congrArg (s x * s y * ·) (twice hc x y)
    have e : ∀ x, s x * s x = s x := fun x => by have := hs x; interval_cases s x <;> rfl
    simp only [mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,e] at b
    simp only [pair,← mul_sum,pow_two]
    simp_rw [show ∀ a b : ℕ, a * (4*b) = 4*(a*b) by intros;ring,← mul_sum,← sum_mul] at b
    exact b
lemma rotate (f : Y → Y → Y → ℕ) : ∑ x, ∑ y, ∑ z, f z x y = ∑ x, ∑ y, ∑ z, f x y z := by
  exact (cyc (fun x y z => f y z x)).trans (cyc f)
lemma indicator (C : Code) (s : Y → ℕ) (hs : ∀ x, s x ≤ 1) :
    3*(∑ x, ∑ y, ∑ z, pt C s x y z) ≤ (∑ x, ∑ y, ∑ z, U C x y z) + 3*(∑ x, ∑ y, ∑ z, pair C s x y z) := by
  have t (x y z : Y) : pt C s x y z + pt C s y z x + pt C s z x y ≤
      U C x y z + pair C s x y z + pair C s y z x + pair C s z x y := by
    have a := hs x;have b := hs y;have c := hs z
    unfold pt pair
    rw [rot (x:=z),←rot (x:=x) (y:=y) (z:=z)]
    interval_cases s x <;> interval_cases s y <;> interval_cases s z <;> simp
  have b := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => sum_le_sum (s:=univ) fun z _ => t x y z
  simp only [sum_add_distrib] at b
  rw [cyc (pt C s),rotate (pt C s),cyc (pair C s),rotate (pair C s)] at b;omega
end Mono
open Mono
theorem ttt {C : Code} (hc : IsCode 23 8 6 C) (q : C.card = 78) (s : Y → ℕ)
    (hs : ∀ x, s x ≤ 1) (he : ∀ x, s x ≠ 0 → deg C {x} = 21) :
    129 * (∑ x, s x) ≤ 1266 + 3*(∑ x, s x)^2 + 12*(∑ x, ∑ y, s x * s y * D C x y) := by
  have b := indicator C s hs
  have e (x : Y) : (∑ y, ∑ z, pt C s x y z) = 42 * s x := by
    simp only [pt,← mul_sum];by_cases p : s x = 0
    · simp [p]
    have t := row hc x;rw [he x p] at t
    rw [show (∑ y, ∑ z, U C x y z) = 42 by omega,mul_comm]
  simp_rw [e] at b
  rw [←mul_sum,gross hc q] at b
  have := diagonal hc s hs; omega
end Rook
#print axioms Rook.ttt
