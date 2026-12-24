import Deg44
open Finset
namespace Cap44
variable (C : Fam) (hc : CWBounds.IsCode 44 12 7 C)

theorem gapsym (i j : Pt) : i ∈ gaps C j → j ∈ gaps C i := by
  intro h
  obtain ⟨_,hij,h⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _,Ne.symm hij,fun A ha hi hj => h A ha hj hi⟩

theorem gapset (i : Pt) : gaps C i = (univ.erase i) \
    (C.filter (i ∈ ·)).biUnion (fun A => A.erase i) := by
  ext j
  simp [gaps, mem_biUnion]
  grind

include hc

theorem pencil44 (i : Pt) : (↑(C.filter (i ∈ ·)) : Set (Finset Pt)).PairwiseDisjoint
    (fun A => A.erase i) := by
  intro A ha B hb ne
  obtain ⟨ha,hi⟩ := mem_filter.mp ha
  obtain ⟨hb,hj⟩ := mem_filter.mp hb
  have hm := (hc.2 A ha B hb ne).trans (card_union_le _ _)
  rw [card_sdiff, card_sdiff, inter_comm B, hc.1 A ha, hc.1 B hb] at hm
  apply disjoint_left.mpr
  intro j h k
  obtain ⟨hne,h⟩ := mem_erase.mp h
  have u : ({j,i} : Finset Pt) ⊆ A ∩ B := by
    intro a ha
    simp at ha
    rcases ha with rfl|rfl
    · exact mem_inter.mpr ⟨h,(mem_erase.mp k).2⟩
    · exact mem_inter.mpr ⟨hi,hj⟩
  have v := card_le_card u
  simp [hne] at v
  omega

theorem gapcard (i : Pt) : #(gaps C i) + 1 + 6 * deg C i = 44 := by
  rw [gapset, card_sdiff_of_subset, card_biUnion (pencil44 C hc i)]
  · have h : ∑ A ∈ C.filter (i ∈ ·), #(A.erase i) = deg C i * 6 := by
      apply sum_const_nat
      intro A ha
      obtain ⟨ha,hi⟩ := mem_filter.mp ha
      rw [card_erase_of_mem hi, hc.1 A ha]
    rw [h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    -- Need to bound 6 * deg independently of subtraction
    have hu := card_le_card (show (C.filter (i ∈ ·)).biUnion (fun A => A.erase i) ⊆ univ.erase i from by
      intro j hj
      obtain ⟨A,_,hm⟩ := mem_biUnion.mp hj
      exact mem_erase.mpr ⟨(mem_erase.mp hm).1,mem_univ _⟩)
    rw [card_biUnion (pencil44 C hc i),h,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hu
    omega
  · intro j hj
    obtain ⟨A,_,hm⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp hm).1,mem_univ _⟩

theorem gapvan (x : Pt → ℝ) (hx : Van C x) (i : Pt) :
    (deg C i : ℝ) * x i - x i = (∑ j ∈ gaps C i, x j) - ∑ j, x j := by
  have hu : (C.filter (i ∈ ·)).biUnion (fun A => A.erase i) ⊆ univ.erase i := by
    intro j hj
    obtain ⟨A,_,hm⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp hm).1,mem_univ _⟩
  have e := sum_sdiff (f:=x) hu
  rw [← gapset,sum_biUnion (pencil44 C hc i)] at e
  have s : (∑ A ∈ C.filter (i ∈ ·), ∑ j ∈ A.erase i, x j) = -(deg C i : ℝ) * x i := by
    calc
      _ = ∑ _A ∈ C.filter (i ∈ ·), -x i := by
        apply sum_congr rfl
        intro A ha
        obtain ⟨ha,hi⟩ := mem_filter.mp ha
        linarith [sum_erase_add A x hi, hx A ha]
      _ = _ := by simp [deg]
  rw [s] at e
  linarith [sum_erase_add univ x (mem_univ i)]
end Cap44
