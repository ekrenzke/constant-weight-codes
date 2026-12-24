import Rook24
open CWBounds Finset SmallLeave
namespace Rook
set_option maxHeartbeats 800000
theorem hh24 {L : Code} (p : Pack24 L) : ∃ x y : Y, x ≠ y ∧ deg L {x}=5 ∧ deg L {y}=5 ∧ deg L {x,y}=0 := by
  have hc : IsCode 23 8 5 L := by
    refine ⟨p.size, ?_⟩
    intro A ha B hb ne
    have := p.sep A ha B hb ne
    have := card_sdiff_add_card_inter A B
    have u := card_sdiff_add_card_inter B A
    rw [inter_comm] at u
    have := p.size A ha
    have := p.size B hb
    rw [card_union_of_disjoint (by exact disjoint_left.mpr (by simp; grind))]
    omega
  let g := fun (x y : Y) => if x ≠ y then 1 - deg L {x,y} else 0
  have tot (x : Y) : (∑ y, g x y) + deg L {x} * 4 = 22 := by
    have t := deficit hc (pack hc (h:=2) (by decide)) (A:={x}) (h:=1) (by simp)
    simp_rw [Finset.pair_comm _ x] at t
    rw [← overV x _ (by simp [g])]
    rw [show (∑ y ∈ V x, g x y) = ∑ y ∈ V x, (1 - deg L {x,y}) from sum_congr rfl (fun y a => ite_eq_left (inV.mp a))]
    exact t
  have degs : (∑ x : Y, deg L {x}) = 110 := by
    have t := count hc (A:=∅) (h:=0) rfl
    rw [sdiff_empty,show deg L ∅ = 22 by simp [deg,p.card]] at t
    exact t
  let low := fun x => if deg L {x} = 5 then 0 else 1
  have lo : ∑ x, low x ≤ 5 := by
    have t : (∑ x : Y, (low x + deg L {x})) ≤ ∑ _ : Y, 5 := by
      apply sum_le_sum; intro x _; have := p.high x; unfold low; split <;> omega
    rw [sum_add_distrib,degs] at t
    simp at t; exact t
  by_contra! hn
  have each (x y : Y) : g x y ≤ low x * g x y + low y * g y x := by
    by_cases a : deg L {x} = 5 <;> by_cases b : deg L {y} = 5
    · by_cases c : x ≠ y
      · have := hn x y c a b; simp [g,c]; omega
      · simp only [g,ite_eq_right c,zero_le]
    all_goals simp [low,a,b,show g y x = g x y by simp only [g,ne_comm,Finset.pair_comm y x]]
  have t := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => each x y
  simp_rw [sum_add_distrib] at t
  rw [sum_comm (f:=fun x y => low y * g y x)] at t
  simp_rw [← mul_sum] at t
  have u := sum_le_sum (s:=univ) (fun x _ => show low x * (∑ y, g x y) + deg L {x} * 4 ≤ 20 + 2 * low x by
    have := tot x; unfold low; split <;> omega)
  have q := sum_congr (s₁:=univ) rfl (fun x _ => tot x)
  rw [sum_add_distrib,← sum_mul,degs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at q
  rw [sum_add_distrib,← sum_mul,degs,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at u
  have h : (∑ x, low x * ∑ y, g x y) ≤ 30 := by omega
  have b : (∑ x, ∑ y, g x y) ≤ 30 + 30 := t.trans (Nat.add_le_add h h)
  omega
end Rook
#print axioms Rook.hh24
