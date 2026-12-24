import Base33
open Finset
namespace P33.Design
variable (P : Design)

theorem symm_gap (i j : Pt) : i ∈ P.gap j ↔ j ∈ P.gap i := by
  simp [gap, ne_comm, disjoint_comm]

theorem total : ∑ i, P.d i = 6 := by
  have h : ∑ i, (P.T i).card = ∑ x, (P.R x).card := by
    have hf i : P.T i = univ.filter fun x => i ∈ P.R x := by ext; simp [P.inc]
    simp_rw [hf, card_filter]
    rw [sum_comm]
    simp
  simp [P.row, Row] at h
  have hx (i) : P.d i + (P.T i).card = 6 := Nat.sub_add_cancel (P.col i)
  have e := sum_congr (s₁ := univ) rfl (fun i _ => hx i)
  rw [sum_add_distrib, h] at e
  simp [Pt] at e
  omega

theorem gap_card (i : Pt) : (P.gap i).card = 2 + 5 * P.d i := by
  let F (x) := (P.R x).erase i
  have hd : (↑(P.T i) : Set Row).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro z hza hzb
    exact (mem_erase.mp hza).1 (card_le_one.mp (P.lin a b hab) _ (mem_inter.mpr
      ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩) _
      (mem_inter.mpr ⟨(P.inc a i).mpr ha, (P.inc b i).mpr hb⟩))
  have hc (x) (hx : x ∈ P.T i) : (F x).card = 5 := by
    rw [show F x = (P.R x).erase i from rfl, card_erase_of_mem ((P.inc x i).mpr hx), P.row]
  have he : P.gap i = (univ.erase i) \ (P.T i).biUnion F := by
    ext j
    by_cases h : i = j
    · simp [h, gap]
    · simp [gap, h, Ne.symm h, F, P.inc, disjoint_left]
  have hl : (P.T i).biUnion F ⊆ univ.erase i := by
    intro j hj
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩
  rw [he, card_sdiff_of_subset hl, card_biUnion hd, sum_congr rfl hc, sum_const]
  have := P.col i
  simp [Pt, d]
  omega

theorem low_card : P.low.card ≤ 6 := by
  calc
    _ = ∑ _i ∈ P.low, 1 := by simp
    _ ≤ ∑ i ∈ P.low, P.d i := sum_le_sum (fun i hi => (mem_filter.mp hi).2)
    _ ≤ ∑ i, P.d i := sum_le_sum_of_subset (subset_univ _)
    _ = _ := P.total

theorem away_card (X : Row) : (P.away X).card = 1 + ∑ i ∈ P.R X, P.d i := by
  let F (i) := (P.T i).erase X
  have hd : (↑(P.R X) : Set Pt).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro z hza hzb
    exact (mem_erase.mp hza).1 (card_le_one.mp (P.dualLin a b hab) _ (mem_inter.mpr
      ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩) _
      (mem_inter.mpr ⟨(P.inc X a).mp ha, (P.inc X b).mp hb⟩))
  have hc (i) (hi : i ∈ P.R X) : (F i).card + P.d i = 5 := by
    rw [show F i = (P.T i).erase X from rfl, card_erase_of_mem ((P.inc X i).mp hi), d]
    have := card_pos.mpr (show (P.T i).Nonempty from ⟨X,(P.inc X i).mp hi⟩)
    have := P.col i
    omega
  have he : P.away X = (univ.erase X) \ (P.R X).biUnion F := by
    ext Y
    by_cases h : X = Y
    · subst Y; simp [away, disjoint_self, ← card_eq_zero, P.row]
    · simp [away, Ne.symm h, F, ← P.inc, disjoint_left]
  have hl : (P.R X).biUnion F ⊆ univ.erase X := by
    intro j hj
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩
  rw [he, card_sdiff_of_subset hl, card_biUnion hd]
  have h := sum_congr rfl hc
  rw [sum_add_distrib,sum_const,P.row] at h
  simp [Row] at *
  omega
end P33.Design
