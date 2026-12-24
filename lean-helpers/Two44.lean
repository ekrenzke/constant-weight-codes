import Tot44
import Aux44

namespace Cap44
open Finset

private theorem meet_one (C : Fam) (hc : CWBounds.IsCode 44 12 7 C)
    {A B : Finset Pt} (ha : A ∈ C) (hb : B ∈ C) (ne : A ≠ B) : #(A ∩ B) ≤ 1 := by
  have hm := (hc.2 A ha B hb ne).trans (card_union_le _ _)
  rw [card_sdiff, card_sdiff, inter_comm B, hc.1 A ha, hc.1 B hb] at hm
  omega

-- A point on A misses some point of every disjoint row B: at most six
-- rows other than A pass through the point and each covers at most one of B.
private theorem meet_gap (C : Fam) (hc : CWBounds.IsCode 44 12 7 C)
    {A B : Finset Pt} (ha : A ∈ C) (hb : B ∈ C) (dis : Disjoint A B)
    {y : Pt} (hy : y ∈ A) (hd : deg C y = 7) : ∃ x ∈ B, x ∈ gaps C y := by
  by_contra! h
  have hny := disjoint_left.mp dis hy
  let F := (C.filter (y ∈ ·)).erase A
  have size : #F = 6 := by
    unfold F
    rw [card_erase_of_mem (mem_filter.mpr ⟨ha,hy⟩)]
    change deg C y - 1 = 6
    omega
  have cov : B ⊆ F.biUnion (fun R => R ∩ B) := by
    intro x hx
    by_contra hn
    apply h x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rintro rfl
      exact hny hx
    intro R hr hyr hxr
    have ne : R ≠ A := by
      rintro rfl
      exact disjoint_left.mp dis hxr hx
    exact hn (mem_biUnion.mpr ⟨R, mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hr,hyr⟩⟩,
      mem_inter.mpr ⟨hxr,hx⟩⟩)
  have bound : #B ≤ ∑ _R ∈ F, 1 := by
    refine (card_le_card cov).trans (card_biUnion_le.trans (sum_le_sum ?_))
    intro R hr
    obtain ⟨hrc,hyr⟩ := mem_filter.mp (mem_erase.mp hr).2
    exact meet_one C hc hrc hb (by rintro rfl; exact hny hyr)
  simp [hc.1 B hb, size] at bound

theorem two44 (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (hs : #C = 41)
    (i : Pt) (_hi : i ∈ lows C) (hm : ∀ j ∈ lows C, #(gaps C j \ lows C) ≤ #(gaps C i \ lows C)) :
    ∀ A ∈ C.filter (i ∈ ·), #(C.filter (Disjoint A)) = 2 → 3 ≤ #(gaps C i \ lows C) := by
  intro A ha h2
  have hac := (mem_filter.mp ha).1
  have n : #(A \ lows C) = 3 := by have := dis44 C hc hs A hac; omega
  obtain ⟨B,D,ne,e⟩ := card_eq_two.mp h2
  obtain ⟨hb,db⟩ := mem_filter.mp (show B ∈ C.filter (Disjoint A) by simp [e])
  obtain ⟨hd,dd⟩ := mem_filter.mp (show D ∈ C.filter (Disjoint A) by simp [e])
  have sub (y : Pt) (hy : y ∈ A \ lows C) : ∃ x ∈ B ∩ D, y ∈ gaps C x := by
    obtain ⟨hya,hyl⟩ := mem_sdiff.mp hy
    have d : deg C y = 7 := (deg44 C hc hs y).resolve_left fun h =>
      hyl (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨x,hx,hg⟩ := meet_gap C hc hac hb db hya d
    obtain ⟨z,hz,hg'⟩ := meet_gap C hc hac hd dd hya d
    have s := gapcard C hc y
    have eq : z = x := card_le_one.mp (show #(gaps C y) ≤ 1 by omega) _ hg' _ hg
    subst z
    exact ⟨x,mem_inter.mpr ⟨hx,hz⟩,gapsym C x y hg⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(A \ lows C) by omega)
  obtain ⟨x,hx,_⟩ := sub y hy
  have inc : A \ lows C ⊆ gaps C x \ lows C := by
    intro z hz
    obtain ⟨w,hw,hwg⟩ := sub z hz
    have eq := card_le_one.mp (meet_one C hc hb hd ne) _ hw _ hx
    subst w
    exact mem_sdiff.mpr ⟨hwg,(mem_sdiff.mp hz).2⟩
  have ge := card_le_card inc
  have lo : x ∈ lows C := by
    have h := card_le_card (sdiff_subset (s := gaps C x) (t := lows C))
    have := gapcard C hc x
    exact mem_filter.mpr ⟨mem_univ _, (deg44 C hc hs x).resolve_right (by omega)⟩
  exact n ▸ ge.trans (hm x lo)
end Cap44
