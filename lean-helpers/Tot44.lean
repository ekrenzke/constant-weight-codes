import Deg44
namespace Cap44
open Finset
variable (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (hs : #C = 41)
include hc hs
private theorem lin44 {A B : Finset Pt} (ha : A ∈ C) (hb : B ∈ C) (ne : A ≠ B) : #(A ∩ B) ≤ 1 := by
  have h := (hc.2 A ha B hb ne).trans (card_union_le _ _)
  rw [card_sdiff, card_sdiff, inter_comm B, hc.1 A ha, hc.1 B hb] at h
  omega

theorem dis44 (A : Finset Pt) (ha : A ∈ C) : #(C.filter (Disjoint A)) + #(A \ lows C) = 5 := by
  have h : ∑ B ∈ C, (#(A ∩ B) + if Disjoint A B then 1 else 0) =
      ∑ B ∈ C, (1 + if B = A then 6 else 0) := by
    apply sum_congr rfl
    intro B hb
    by_cases he : B = A
    · subst B
      simp only [disjoint_iff_inter_eq_empty, ← card_eq_zero, inter_self, hc.1 A ha]
      simp
    have hu := lin44 C hc hs ha hb (Ne.symm he)
    simp only [ite_eq_right he, disjoint_iff_inter_eq_empty, ← card_eq_zero]
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' _ A _ , ite_eq_left ha, ← card_filter,
    sum_const, smul_eq_mul, hs] at h
  have hg : ∑ B ∈ C, #(A ∩ B) = ∑ i ∈ A, (6 + if i ∉ lows C then 1 else 0) := by
    simp_rw [← filter_mem_eq_inter, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← card_filter]
    change deg C i = _
    rcases deg44 C hc hs i with hi|hi <;> simp [lows, hi]
  rw [hg, sum_add_distrib, ← card_filter, ← sdiff_eq_filter, sum_const, smul_eq_mul, hc.1 A ha] at h
  change 6 * 7 + #(A \ lows C) + #(C.filter (Disjoint A)) = 41 * 1 + 6 at h
  omega

theorem tot44 (i : Pt) (hi : i ∈ lows C)
    (hm : ∀ j ∈ lows C, #(gaps C j \ lows C) ≤ #(gaps C i \ lows C)) :
    ∑ A ∈ C.filter (i ∈ ·), #(C.filter (Disjoint A)) = 7 + #(gaps C i \ lows C) := by
  let D := C.filter (i ∈ ·)
  let H := univ \ lows C
  have hD : #D = 6 := (mem_filter.mp hi).2
  have hH : #H = 23 := by simp [H, card_sdiff, size44 C hc hs, Pt]
  have hs1 : ∑ A ∈ D, (#(C.filter (Disjoint A)) + #(A \ lows C)) = #D * 5 :=
    sum_const_nat fun A hA => dis44 C hc hs A (mem_filter.mp hA).1
  rw [sum_add_distrib, hD] at hs1
  have e (A : Finset Pt) : A \ lows C = H.filter (· ∈ A) := by ext; simp [H, and_comm]
  have hs2 : ∑ j ∈ H, (#(D.filter (j ∈ ·)) + if j ∈ gaps C i then 1 else 0) = #H * 1 := by
    apply sum_const_nat
    intro j hj
    have ne : j ≠ i := by rintro rfl; exact (mem_sdiff.mp hj).2 hi
    by_cases hgap : j ∈ gaps C i
    · rw [ite_eq_left hgap]
      have he : D.filter (j ∈ ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro A ha
        obtain ⟨hd, ha⟩ := mem_filter.mp ha
        obtain ⟨hb, hiA⟩ := mem_filter.mp hd
        exact (mem_filter.mp hgap).2.2 A hb hiA ha
      simp [he]
    rw [ite_eq_right hgap, add_zero]
    simp [gaps, ne] at hgap
    obtain ⟨A, ha, hiA, hjA⟩ := hgap
    apply card_eq_one.mpr
    refine ⟨A, ?_⟩
    ext B
    simp only [mem_filter, D, mem_singleton]
    constructor
    · rintro ⟨⟨hb, hiB⟩, hjB⟩
      by_contra hn
      have hu := lin44 C hc hs hb ha hn
      have hs' : ({j,i} : Finset Pt) ⊆ B ∩ A := by simp [Finset.insert_subset_iff, hiB, hiA, hjB, hjA]
      have hcard := card_le_card hs'
      simp [ne] at hcard
      omega
    · rintro rfl; exact ⟨⟨ha, hiA⟩, hjA⟩
  rw [sum_add_distrib, ← card_filter, hH] at hs2
  have eg : H.filter (· ∈ gaps C i) = gaps C i \ lows C := (e _).symm
  rw [eg] at hs2
  simp_rw [e, card_filter] at hs1
  simp_rw [card_filter] at hs2
  rw [sum_comm] at hs2
  change ∑ A ∈ D, #(C.filter (Disjoint A)) = _
  simp_rw [card_filter]
  omega
end Cap44
#print axioms Cap44.tot44
