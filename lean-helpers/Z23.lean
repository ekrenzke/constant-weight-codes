import Strong23
import Extra23
import Pay23
open CWBounds Finset SmallLeave
namespace Rook
namespace Mono
set_option maxHeartbeats 1200000
variable {C : Code} {x y z : Y}
def allS (C : Code) (s : Y → ℕ) (x y z : Y) := s x * s y * s z * U C x y z
def twoL (C : Code) (s : Y → ℕ) (x y z : Y) := if y ∈ L C x then allS C s x y z else 0
def allL (C : Code) (s : Y → ℕ) (x y z : Y) := if y ∈ L C x ∧ z ∈ L C y ∧ x ∈ L C z then allS C s x y z else 0
lemma indicatorPlus (C : Code) (s : Y → ℕ) (hs : ∀ x, s x ≤ 1) :
    (∑ x, ∑ y, ∑ z, allS C s x y z) + 3*(∑ x, ∑ y, ∑ z, pt C s x y z) ≤ (∑ x, ∑ y, ∑ z, U C x y z) + 3*(∑ x, ∑ y, ∑ z, pair C s x y z) := by
  have t (x y z : Y) : allS C s x y z + pt C s x y z + pt C s y z x + pt C s z x y ≤
      U C x y z + pair C s x y z + pair C s y z x + pair C s z x y := by
    have a := hs x;have b := hs y;have c := hs z
    unfold pt pair allS
    rw [rot (x:=z),←rot (x:=x) (y:=y) (z:=z)]
    interval_cases s x <;> interval_cases s y <;> interval_cases s z <;> simp
  have b := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => sum_le_sum (s:=univ) fun z _ => t x y z
  simp only [sum_add_distrib] at b
  rw [cyc (pt C s),rotate (pt C s),cyc (pair C s),rotate (pair C s)] at b;omega
lemma compareS (C : Code) (s : Y → ℕ) :
    3*(∑ x, ∑ y, ∑ z, twoL C s x y z) ≤ 2*(∑ x, ∑ y, ∑ z, allS C s x y z) + (∑ x, ∑ y, ∑ z, allL C s x y z) := by
  have t (x y z : Y) : twoL C s x y z + twoL C s y z x + twoL C s z x y ≤
      2*allS C s x y z + allL C s x y z := by
    have eq (x y z : Y) : allS C s x y z = allS C s y z x := by unfold allS;rw [rot];ring
    unfold twoL allL
    rw [eq z, ←eq x y z]
    split_ifs <;> first | omega | tauto
  have b := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => sum_le_sum (s:=univ) fun z _ => t x y z
  simp only [sum_add_distrib,←mul_sum] at b
  rw [cyc (twoL C s),rotate (twoL C s)] at b;omega
lemma lowerS (hc : IsCode 23 8 6 C) (s : Y → ℕ) (hs : ∀ x, s x ≤ 1) (h22 : (∑ x, s x) ≤ 22) :
    ((∑ x, s x) - 18)*(∑ x, ∑ y, s x*s y*D C x y) ≤ (∑ x, ∑ y, ∑ z, twoL C s x y z) := by
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases e : y ∈ L C x
  · have b : (∑ z, (U C x y z + s z)) ≤ ∑ z, (s z * U C x y z + 1) := by
      refine sum_le_sum fun z _ => ?_
      have := hs z; interval_cases s z <;> simp [leU]
    rw [sum_add_distrib,sum_add_distrib,totalU hc (neqL e),sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at b
    have de := inL.mp e
    have d : ((∑ x, s x) - 18)*D C x y ≤ (∑ z, s z * U C x y z) := by
      by_cases t : (∑ x, s x) ≤ 18
      · simp [Nat.sub_eq_zero_of_le t]
      have sub : (∑ x, s x) - 18 + 18 = (∑ x, s x) := by omega
      rw [show D C x y = D C x y - 1 + 1 by omega, mul_add,mul_one]
      have r := Nat.mul_le_mul_right (D C x y - 1) (show (∑ x, s x) - 18 ≤ 4 by omega)
      omega
    simp only [twoL,e,ite_true,allS,mul_assoc,←mul_sum]
    convert Nat.mul_le_mul_left (s x * s y) d using 1 <;> ring
  · have : D C x y = 0 := by rw [inL] at e;omega
    simp [this]
lemma upperL (hc : IsCode 23 8 6 C) (s : Y → ℕ) (hs : ∀ x, s x ≤ 1)
    (he : ∀ x, s x ≠ 0 → deg C {x} = 21) (x y : Y) :
    (∑ z, allL C s x y z) + s x*s y*D C x y + 4*(s x*s y*RP C x y) ≤ s x*s y*I C x y := by
  by_cases ex : s x = 0
  · simp [ex,allL,allS]
  by_cases ey : s y = 0
  · simp [ey,allL,allS]
  by_cases m : y ∈ L C x
  swap
  · have : D C x y = 0 := by rw [inL] at m;omega
    simp [RP,this,allL,m]
  have a := he x ex
  have b := he y ey
  have hx : s x = 1 := by have := hs x;omega
  have hy : s y = 1 := by have := hs y;omega
  simp only [hx,hy,one_mul,RP,a,ite_true]
  have t : (∑ z, allL C s x y z) + h C x y + h C y x ≤ 1 + 4*D C x y + I C x y := by
    unfold h I
    simp_rw [swapU (x:=y) (y:=x)]
    rw [add_assoc,← sum_union_inter, ←totalU hc (neqL m),← add_assoc]
    apply Nat.add_le_add_right
    rw [show F C x ∪ F C y = univ.filter (fun z => z ∈ F C x ∪ F C y) by ext;simp,
      sum_filter,←sum_add_distrib]
    apply sum_le_sum;intro z _
    unfold allL
    by_cases q : z ∈ F C x ∪ F C y
    · have r : ¬ (y ∈ L C x ∧ z ∈ L C y ∧ x ∈ L C z) := by
        rintro ⟨_,p,t⟩
        rcases mem_union.mp q with l|l
        · exact disjoint_left.mp disj (swapL.mp t) l
        · exact disjoint_left.mp disj p l
      simp [r,q]
    · simp only [q,ite_false,add_zero,allS,hx,hy,one_mul]
      split
      · simpa using Nat.mul_le_mul_right (U C x y z) (hs z)
      · omega
  have u := (satStrong hc a).2 y m
  have v := (satStrong hc b).2 x (swapL.mp m)
  rw [swapD] at v
  have de := inL.mp m
  by_cases d : 2 ≤ D C x y
  · have := u.2.1 d;have := v.2.1 d;omega
  omega
end Mono
open Mono
set_option maxHeartbeats 2000000
theorem tttPlus {C : Code} (hc : IsCode 23 8 6 C) (q : C.card = 78) (s : Y → ℕ)
    (hs : ∀ x, s x ≤ 1) (he : ∀ x, s x ≠ 0 → deg C {x} = 21) :
    ∃ N Z : ℕ, N+129 * (∑ x, s x) ≤ 1266 + 3*(∑ x, s x)^2 + 12*(∑ x, ∑ y, s x * s y * D C x y) ∧
     3*((∑ x, s x)-18)*(∑ x, ∑ y, s x * s y * D C x y) ≤ 2*N+Z ∧
     Z+(∑ x, ∑ y, s x * s y * D C x y)+4*(∑ x, ∑ y, s x * s y * RP C x y) ≤ (∑ x, ∑ y, s x * s y * I C x y) := by
  refine ⟨∑ x, ∑ y, ∑ z, allS C s x y z, ∑ x, ∑ y, ∑ z, allL C s x y z, ?_, ?_, ?_⟩
  · have b := indicatorPlus C s hs
    have e (x : Y) : (∑ y, ∑ z, pt C s x y z) = 42 * s x := by
      simp only [pt,← mul_sum];by_cases p : s x = 0
      · simp [p]
      have t := row hc x;rw [he x p] at t
      rw [show (∑ y, ∑ z, U C x y z) = 42 by omega,mul_comm]
    simp_rw [e] at b
    rw [←mul_sum,gross hc q] at b
    have := diagonal hc s hs; omega
  · have a : (∑ x, s x) ≤ 22 := by
      have e (x : Y) : 21 * s x ≤ deg C {x} := by
        by_cases u : s x = 0
        · simp [u]
        rw [he x u];have := hs x;omega
      have t := sum_le_sum (s:=univ) fun x _ => e x
      have z := SmallLeave.count hc (A:=∅) (h:=0) (by simp)
      simp only [sdiff_empty,insert_empty_eq,show deg C ∅ = C.card by simp [deg]] at z
      rw [←mul_sum,z,q] at t; omega
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 3 (lowerS hc s hs a)).trans (compareS C s)
  · simp only [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => upperL hc s hs he x y
end Rook
#print axioms Rook.tttPlus
