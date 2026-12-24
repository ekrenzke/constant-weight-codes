import Base44
namespace Cap44
open Finset

theorem bd44 (C : Fam) (hc : CWBounds.IsCode 44 12 7 C)
    (dis : ∀ B ∈ C, #(C.filter (Disjoint B)) + #(B \ lows C) = 5)
    (i : Pt) (hi : i ∈ lows C) :
    ∀ B ∈ C, 0 < #((C.filter (i ∈ ·)).filter (fun A => Disjoint A B)) →
      #(B ∩ (gaps C i \ lows C)) ≤ 3 ∧
      #((C.filter (i ∈ ·)).filter (fun A => Disjoint A B)) + #(B ∩ (gaps C i \ lows C)) ≤ 5 := by
  let D := C.filter (i ∈ ·)
  let S := gaps C i \ lows C
  intro B hB hpos
  have h1 : #(D.filter (fun A => Disjoint A B)) + #(B ∩ S) ≤ 5 := by
    rw [← dis B hB]
    apply Nat.add_le_add <;> apply card_le_card <;> intro A hA
    · obtain ⟨hA,h⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨(mem_filter.mp hA).1, h.symm⟩
    · obtain ⟨hA,h⟩ := mem_inter.mp hA
      exact mem_sdiff.mpr ⟨hA,(mem_sdiff.mp h).2⟩
  refine ⟨?_,h1⟩
  obtain ⟨X,hX⟩ := card_pos.mp hpos
  have ni : i ∉ B := disjoint_left.mp (mem_filter.mp hX).2 (mem_filter.mp (mem_filter.mp hX).1).2
  let E := D.filter fun A => ¬ Disjoint A B
  have hh (A) (h : A ∈ E) : ∃ j, j ∈ A ∧ j ∈ B := not_disjoint_iff.mp (mem_filter.mp h).2
  choose! f hf using hh
  have h2 : #E ≤ #(B \ S) := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro A hA
      obtain ⟨ha,hiA⟩ := mem_filter.mp (mem_filter.mp hA).1
      exact mem_sdiff.mpr ⟨(hf A hA).2,fun h => (mem_filter.mp (mem_sdiff.mp h).1).2.2 A ha hiA (hf A hA).1⟩
    · intro A hA X hXhe e
      obtain ⟨ha,hiA⟩ := mem_filter.mp (mem_filter.mp hA).1
      obtain ⟨hx,hiX⟩ := mem_filter.mp (mem_filter.mp hXhe).1
      by_contra ne
      have hm := (hc.2 A ha X hx ne).trans (card_union_le _ _)
      rw [card_sdiff, card_sdiff, inter_comm X, hc.1 A ha, hc.1 X hx] at hm
      have hni : i ≠ f A := by intro he; exact ni (he.symm ▸ (hf A hA).2)
      have sub : ({i, f A} : Finset Pt) ⊆ A ∩ X := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
        exact ⟨⟨hiA,hiX⟩, (hf A hA).1, e.symm ▸ (hf X hXhe).1⟩
      have hc2 := card_le_card sub
      rw [card_pair hni] at hc2
      omega
  rw [card_sdiff, inter_comm S B, hc.1 B hB] at h2
  have hd : #D = 6 := (mem_filter.mp hi).2
  have ht : #(D.filter (fun A => Disjoint A B)) + #E = 6 := (card_filter_add_card_filter_not (s:=D) (fun A => Disjoint A B)).trans hd
  change #(B ∩ S) ≤ 3
  omega

#print axioms bd44
end Cap44
