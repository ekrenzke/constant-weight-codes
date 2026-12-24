import Deg44
namespace Cap44
open Finset

theorem part44 (C : Fam) (hc : CWBounds.IsCode 44 12 7 C) (hs : #C = 41)
    (i : Pt) (hi : i ∈ lows C) (hm : ∀ j ∈ lows C, #(gaps C j \ lows C) ≤ #(gaps C i \ lows C)) :
    ∀ A ∈ C.filter (i ∈ ·), ∑ B ∈ C with Disjoint A B, #(B ∩ (gaps C i \ lows C)) = #(gaps C i \ lows C) := by
  intro A ha
  obtain ⟨ha, hai⟩ := mem_filter.mp ha
  let S := gaps C i \ lows C
  have ov {B D : Finset Pt} (hb : B ∈ C) (hd : D ∈ C) (ne : B ≠ D) : #(B ∩ D) ≤ 1 := by
    have h := (hc.2 B hb D hd ne).trans (card_union_le _ _)
    rw [card_sdiff, card_sdiff, inter_comm D, hc.1 B hb, hc.1 D hd] at h
    omega
  have one (j : Pt) (hj : j ∈ S) : #((C.filter (Disjoint A)).filter (j ∈ ·)) = 1 := by
    obtain ⟨hj,hl⟩ := mem_sdiff.mp hj
    obtain ⟨ne,ng⟩ := (mem_filter.mp hj).2
    have nja := ng A ha hai
    let F := C.filter (j ∈ ·)
    have size : #F = 7 := (deg44 C hc hs j).resolve_left (fun h => hl (mem_filter.mpr ⟨mem_univ _, h⟩))
    have ni {B} (hb : B ∈ F) : i ∉ B := by
      obtain ⟨hb,hj⟩ := mem_filter.mp hb
      exact fun h => ng B hb h hj
    have pw : (↑F : Set (Finset Pt)).PairwiseDisjoint (fun B => B.erase j) := by
      intro B hb D hd neu
      obtain ⟨hb,hjb⟩ := mem_filter.mp hb
      obtain ⟨hd,hjd⟩ := mem_filter.mp hd
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨xn,xm⟩ := mem_erase.mp hx
      exact xn (card_le_one.mp (ov hb hd neu) x (mem_inter.mpr ⟨xm,(mem_erase.mp hy).2⟩) j (mem_inter.mpr ⟨hjb,hjd⟩))
    let U := F.biUnion (fun B => B.erase j)
    have sz : #U = 42 := by
      unfold U
      rw [card_biUnion pw]
      have h : ∑ B ∈ F, #(B.erase j) = #F * 6 := by
        apply sum_const_nat
        intro B hb
        obtain ⟨hb,hj⟩ := mem_filter.mp hb
        rw [card_erase_of_mem hj, hc.1 B hb]
      rw [h,size]
    have eq : U = ((univ : Finset Pt).erase j).erase i := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨B,hb,hx⟩ := mem_biUnion.mp hx
        exact mem_erase.mpr ⟨fun h => ni hb (h ▸ (mem_erase.mp hx).2), mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩⟩
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩), card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,sz]
    have cov : ∑ B ∈ F, #(A ∩ B) = 6 := by
      have ue : A ∩ U = A.erase i := by
        rw [eq]; ext x; simp only [mem_inter,mem_erase,mem_univ,and_true]
        by_cases h : x = j <;> simp [h,nja,and_comm]
      have h := congrArg card ue
      rw [card_erase_of_mem hai,hc.1 A ha] at h
      have h1 : A ∩ U = F.biUnion (fun B => A ∩ B) := by
        ext x
        by_cases hx : x = j
        · simp [hx,nja]
        simp [U,hx, and_comm, and_assoc, ← exists_and_left]
      rw [h1, card_biUnion] at h
      · exact h
      intro B hb D hd n
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨xa,xb⟩ := mem_inter.mp hx
      have xj : x ≠ j := fun e => nja (e ▸ xa)
      exact disjoint_left.mp (pw hb hd n) (mem_erase.mpr ⟨xj,xb⟩) (mem_erase.mpr ⟨xj,(mem_inter.mp hy).2⟩)
    have add : ∑ B ∈ F, (#(A ∩ B) + if Disjoint A B then 1 else 0) = #F * 1 := by
      apply sum_const_nat
      intro B hb
      have h := ov ha (mem_filter.mp hb).1 (fun e => ni hb (e ▸ hai))
      by_cases d : Disjoint A B
      · simp [d, disjoint_iff_inter_eq_empty.mp d]
      have hh : #(A ∩ B) ≠ 0 := fun e => d (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e))
      rw [if_neg d]; omega
    rw [sum_add_distrib,cov,← card_filter,size] at add
    have hh : (C.filter (Disjoint A)).filter (j ∈ ·) = F.filter (Disjoint A) := by ext; simp [F,and_comm,and_left_comm]
    rw [hh]; exact Nat.add_left_cancel (show 6 + #(F.filter (Disjoint A)) = 6 + 1 from add)
  have hf (B : Finset Pt) : #(B ∩ S) = ∑ j ∈ S, if j ∈ B then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter,inter_comm]
  change ∑ B ∈ C with Disjoint A B, #(B ∩ S) = #S
  simp_rw [hf]
  rw [sum_comm]
  simp_rw [← card_filter]
  simpa using sum_const_nat one
end Cap44
#print axioms Cap44.part44
