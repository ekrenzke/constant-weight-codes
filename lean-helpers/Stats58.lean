import Base58
open Finset
namespace P58.Design
variable (P : Design)

theorem symm_gap (i j : Pt) : i ∈ P.gap j ↔ j ∈ P.gap i := by
  simp [gap, ne_comm, disjoint_comm]

theorem sum_d : ∑ i, P.d i = 8 := by
  have h : ∑ i, (P.T i).card = ∑ x, (P.R x).card := by
    have hf i : P.T i = univ.filter fun x => i ∈ P.R x := by ext; simp [P.inc]
    simp_rw [hf, card_filter]
    rw [sum_comm]
    simp
  simp [P.row, Row] at h
  have hx (i) : P.d i + (P.T i).card = 8 := Nat.sub_add_cancel (P.col i)
  have e := sum_congr (s₁ := univ) rfl (fun i _ => hx i)
  rw [sum_add_distrib, h] at e
  simp [Pt] at e
  omega

theorem card_gap (i : Pt) : (P.gap i).card = 2 + 7 * P.d i := by
  let F (x) := (P.R x).erase i
  have hd : (↑(P.T i) : Set Row).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro z hza hzb
    exact (mem_erase.mp hza).1 (card_le_one.mp (P.lin a b hab) _ (mem_inter.mpr
      ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩) _
      (mem_inter.mpr ⟨(P.inc a i).mpr ha, (P.inc b i).mpr hb⟩))
  have hc (x) (hx : x ∈ P.T i) : (F x).card = 7 := by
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
end P58.Design
