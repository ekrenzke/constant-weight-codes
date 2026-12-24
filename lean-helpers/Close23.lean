import Strong23
import Pay23
import OA23
import Z23
import Agg23
import High23

namespace Rook
open Finset CWBounds SmallLeave
variable {C : Code}

private lemma rMax (hc : IsCode 23 8 6 C) (y : Y) (hy : deg C {y} ≠ 21) :
    r C y + (L C y).card ≤ 10 + 5*A C y := by
  have e : (∑ x ∈ L C y, RP C x y) = r C y := by
    apply sum_subset (subset_univ _)
    intro x _ m
    have d : D C x y = 0 := by rw [swapL, inL] at m; omega
    simp [RP,d]
  have v : (∑ x ∈ L C y, (RP C x y+1)) ≤ ∑ x ∈ L C y, D C y x := by
    apply sum_le_sum
    intro x m
    have := inL.mp m
    rw [swapD] at this ⊢
    unfold RP; split <;> omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,LsumD,eqD hc,e] at v
  simp [ns,hy] at v
  omega

private lemma smalla (hc : IsCode 23 8 6 C) (y : Y) (hy : deg C {y} ≠ 21)
    (ha : A C y ≤ 4)
    (hi : iScore C y + 11*(F C y).card + 2*A C y ≤ (F C y).card^2 + 40 + 2*(1-ns C y)) :
    3*r C y + 2*iScore C y ≤ 12*A C y + 4*jPay C y := by
  have mr := rMax hc y hy
  by_cases iz : iScore C y = 0
  swap
  · have h16 : 16 ≤ deg C {y} := by unfold A at ha; omega
    have fg := (iScore_pos hc iz).2 h16
    have := sizes hc y
    have := iScore_le hc y
    simp [ns,hy] at hi
    interval_cases (F C y).card <;> norm_num at hi <;> omega
  by_cases large : 10 + A C y ≤ (L C y).card
  · omega
  obtain ⟨s, sb, sd, sl⟩ := singles hc y hy
  have lk : (L C y).card ≤ 11 := by
    by_contra! z
    have b : (L C y).card ≤ 13 := by omega
    interval_cases (L C y).card <;> norm_num at sb <;> omega
  have pay (x : Y) (xs : deg C {x} = 21) (d : 2 ≤ D C x y) :
      4*D C x y ≤ h C x y ∧ h C x y + 1 ≤ (L C y).card + I C x y := by
    have m : y ∈ L C x := inL.mpr (by omega)
    exact ⟨((satStrong hc xs).2 y m).2.1 d,h_bnd hc m⟩
  by_cases hard : A C y = 1 ∧ 9 ≤ (L C y).card
  · have rp : 2*r C y ≤ 2*jPay C y + ∑ x, s x := by
      unfold r jPay
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro x _
      unfold RP
      split
      · rename_i xs
        by_cases d : 2 ≤ D C x y
        · have := (pay x xs d).1; have := sl x d; omega
        · omega
      · omega
    obtain ⟨a1,nine⟩ := hard
    have b : (L C y).card ≤ 10 := by omega
    interval_cases (L C y).card <;> norm_num at sb <;> omega
  have rp : r C y ≤ jPay C y := by
    apply sum_le_sum
    intro x _
    unfold RP; split
    · rename_i xs
      by_cases d : 2 ≤ D C x y
      · obtain ⟨hh,hb⟩ := pay x xs d
        by_cases a0 : A C y = 0
        · have := T1 hc y
          simp [ns,hy] at this
          by_contra! z
          exact no9 hc (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases short : (L C y).card < 9
          · omega
          by_cases d2 : D C x y = 2
          · have := sd x (by omega); have := sl x d; omega
          · omega
      · omega
    · omega
  omega

private lemma total78 (hc : IsCode 23 8 6 C) (q : C.card = 78) :
    (∑ x, (1 - ns C x)) = 8 + ∑ x, A C x := by
  have s := SmallLeave.count hc (A:=∅) (h:=0) (by simp)
  simp only [sdiff_empty,insert_empty_eq,show deg C ∅ = C.card by simp [deg]] at s
  have b := sum_congr (s₁:=univ) rfl fun x _ => T1 hc x
  rw [sum_add_distrib,sum_add_distrib,s,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at b
  have c := sum_congr (s₁:=univ) rfl fun x _ => show 1 - ns C x + ns C x = 1 by
    unfold ns; split <;> omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at c
  omega

private lemma finish23 {S N Z E F M : ℕ} (start : 8 ≤ S) (stop : S ≤ 23)
    (a : N+129*S ≤ 1266+3*S^2+12*E) (b : 3*(S-18)*E ≤ 2*N+Z) (c : Z+E+4*F ≤ M)
    (d : 96 + 2*M ≤ 6*S + 3*F) : False := by
  interval_cases S <;> norm_num at a b <;> omega


theorem close3 (hc : IsCode 23 8 6 C) (q : C.card = 78)
    (h3 : ∀ x, deg C {x}=21 → (L C x).card ≤ 3) : False := by
  let s := fun x => 1 - ns C x
  have hs (x : Y) : s x ≤ 1 := Nat.sub_le _ _
  have he (x : Y) (hx : s x ≠ 0) : deg C {x} = 21 := by
    unfold s ns at hx; split at hx <;> simp_all only [tsub_self, ne_eq, not_true_eq_false]
  obtain ⟨N,Z,tn,tz,tm⟩ := tttPlus hc q s hs he
  have total : (∑ x, s x) = 8 + ∑ x, A C x := total78 hc q
  have stop : (∑ x, s x) ≤ 23 := by
    calc
      _ ≤ ∑ _ : Y, 1 := sum_le_sum fun x _ => hs x
      _ = 23 := by simp
  apply finish23 (by omega : 8 ≤ ∑ x, s x) stop tn tz tm
  by_cases big : ∃ y, 9 ≤ A C y
  · obtain ⟨y,hy⟩ := big
    have b := (highN hc y).2 (by omega)
    have small : (∑ x ∈ univ.erase y, iScore C x) ≤ 3 * ∑ x ∈ univ.erase y, A C x := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => iScore_lim hc x
    have i := sum_erase_add _ (iScore C) (mem_univ y)
    have a := sum_erase_add _ (A C) (mem_univ y)
    have g : (∑ x, ∑ y, s x*s y*I C x y) ≤ ∑ x, iScore C x := ss23 C
    omega
  push Not at big
  have hr (y : Y) (hy : deg C {y} ≠ 21) :
      3*r C y + 2*iScore C y ≤ 12*A C y + 4*jPay C y := by
    have := big y
    by_cases z : A C y ≤ 4
    · exact smalla hc y hy z (high2 hc y)
    · exact largea hc y (by omega) (by omega)
  have agg : 6*(∑ x, s x) + 2*(∑ x, ∑ y, s x*s y*I C x y) ≤
      12*(∑ x, A C x)+3*(∑ x, ∑ y, s x*s y*RP C x y) := agg23 hc h3 hr
  omega
end Rook
#print axioms Rook.close3
