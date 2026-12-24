import Base44
open Finset
namespace Cap44

theorem few (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (S : Finset Pt) (D : Fam)
    (R : Finset Pt → Finset Pt → Prop) [∀ A B, Decidable (R A B)]
    (part : ∀ A ∈ D, ∑ B ∈ C with R A B, #(B ∩ S) = #S)
    (size : #D = 6)
    (tot : ∑ A ∈ D, #(C.filter (R A)) = 7 + #S)
    (bd : ∀ B ∈ C, 0 < #(D.filter (fun A => R A B)) →
       #(B ∩ S) ≤ 3 ∧ #(D.filter (fun A => R A B)) + #(B ∩ S) ≤ 5)
    (two : ∀ A ∈ D, #(C.filter (R A)) = 2 → 3 ≤ #S)
    (small : #S ≤ 4) : #S ≤ 1 := by
  by_contra! large
  obtain ⟨A,hA,h⟩ : ∃ A ∈ D, #(C.filter (R A)) ≤ 1 := by
    by_contra! ht
    have h : ∑ _ ∈ D, (2 : ℕ) ≤ ∑ A ∈ D, #(C.filter (R A)) :=
      sum_le_sum (fun i hi => ht i hi)
    rw [tot, sum_const, size, smul_eq_mul] at h
    omega
  have hp := part A hA
  have he : #(C.filter (R A)) = 1 := by
    rcases h.eq_or_lt with eq|lt
    · exact eq
    rw [card_eq_zero.mp (by omega : #(C.filter (R A)) = 0), sum_empty] at hp
    omega
  obtain ⟨B,hB⟩ := card_eq_one.mp he
  have hb := mem_filter.mp (hB.symm ▸ (mem_singleton_self B) : B ∈ C.filter (R A))
  rw [hB, sum_singleton] at hp
  have sub : S ⊆ B := by
    have eq := eq_of_subset_of_card_le (inter_subset_right (s₁ := B) (s₂ := S)) hp.ge
    exact fun i hi => (mem_inter.mp (eq.symm ▸ hi : i ∈ B ∩ S)).1
  have hr := bd B hb.1 (card_pos.mpr ⟨A, mem_filter.mpr ⟨hA,hb.2⟩⟩)
  have lower : ∑ _ ∈ D, (3 : ℕ) ≤ ∑ A ∈ D, (#(C.filter (R A)) + if R A B then 2 else 0) := by
    apply sum_le_sum
    intro a ha
    split_ifs with hab
    · have h : 0 < #(C.filter (R a)) := card_pos.mpr ⟨B, mem_filter.mpr ⟨hb.1,hab⟩⟩
      omega
    · have h : ∑ b ∈ C with R a b, #(b ∩ S) ≤ ∑ _ ∈ C.filter (R a), (1 : ℕ) := by
        apply sum_le_sum
        intro b hb'
        obtain ⟨hbc,hrb⟩ := mem_filter.mp hb'
        have ne : b ≠ B := by rintro rfl; contradiction
        apply le_trans (card_le_card (show b ∩ S ⊆ b ∩ B from fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).1, sub (mem_inter.mp hi).2⟩))
        have dis := hc.2 b hbc B hb.1 ne
        have hl := card_union_le (b \ B) (B \ b)
        have e := card_sdiff_add_card_inter b B
        have e' := card_sdiff_add_card_inter B b
        rw [inter_comm] at e'
        have hb7 := hc.1 b hbc
        have := hc.1 B hb.1
        omega
      rw [part a ha, sum_const, smul_eq_mul, mul_one] at h
      specialize two a ha
      omega
  rw [sum_const, size, smul_eq_mul, sum_add_distrib, tot, ← sum_filter, sum_const, smul_eq_mul] at lower
  omega
end Cap44
#print axioms Cap44.few
