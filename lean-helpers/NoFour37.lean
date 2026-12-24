import Low37
import Heavy37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

theorem noFour37 (g : P.Good) (hv : 4 ≤ #P.V) {i} (hi : i ∈ P.U) :
    risk P.C i ≤ 3 := by
  have hn : Fintype.card Pt = 43 := by simp [Pt]
  have hd : defect P.C i = 1 := (mem_filter.mp hi).2
  let N := extra P.C i
  let S := N ∩ P.W
  have pos (j) (hj : j ∈ N) : 1 ≤ defect P.C j := by
    have := regular hn P.pack j
    by_contra! lt
    have t := (ExtendPlane.symm i j).mp hj
    rw [singleton_extra hn P.pack (by omega), mem_singleton] at t
    subst j; omega
  have t : risk P.C i = ∑ B ∈ rogue P.C, lost P.C i B := by
    rw [← lost_sum, rogue, sum_filter]
    apply sum_congr rfl
    intro B hb
    split
    · rfl
    rename_i hm
    have hz : miss P.C B = 0 := by omega
    apply sum_eq_zero
    intro A ha
    split
    · rename_i hAB
      have m : A ∈ P.C.filter (fun X => #(B ∩ X) = 0) :=
        mem_filter.mpr ⟨(mem_filter.mp ha).1, by rw [inter_comm, hAB]⟩
      have a := card_pos.mpr ⟨A,m⟩
      unfold miss at hz
      omega
    · rfl
  have z : risk P.C i ≤ ∑ j ∈ S, deg (rogue P.C) j := by
    rw [t, deg_sum]
    apply sum_le_sum
    intro B hb
    have hB := (mem_filter.mp hb).1
    have small : #(P.G i ∩ B) ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨xg,xb⟩ := mem_inter.mp hx
      obtain ⟨yg,yb⟩ := mem_inter.mp hy
      rcases (mem_filter.mp (g i hi x xg y yg)).2 with h|h
      · exact h.symm
      · exact False.elim (((pair_iff x y).mp h B hB xb) yb)
    have sub : B ∩ extra P.C i ⊆ (P.G i ∩ B) ∪ (S ∩ B) := by
      intro j hj
      obtain ⟨jb,jn⟩ := mem_inter.mp hj
      have := pos j jn
      by_cases hu : defect P.C j = 1
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨jn, mem_filter.mpr ⟨mem_univ _,hu⟩⟩, jb⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨jn, mem_filter.mpr ⟨mem_univ _,by omega⟩⟩, jb⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    have := lost_eq P.pack hd hB
    omega
  have u : ∑ j ∈ S, deg (rogue P.C) j ≤ ∑ _j ∈ S, (3 : ℤ) := by
    apply sum_le_sum
    intro j hj
    have dj : 2 ≤ defect P.C j := (mem_filter.mp (mem_inter.mp hj).2).2
    have p := P.p37 hv (i := j) (by omega)
    rw [split_defect] at p
    omega
  have v : ∑ j ∈ N, (1 + if j ∈ P.W then (1 : ℤ) else 0) ≤ ∑ j ∈ N, defect P.C j := by
    apply sum_le_sum
    intro j hj
    split
    · rename_i w
      have := (mem_filter.mp w).2
      omega
    · simpa using pos j hj
  rw [sum_add_distrib, ← ExtendPlane.count, filter_mem_eq_inter, sum_const, nsmul_eq_mul] at v
  rw [sum_const, nsmul_eq_mul] at u
  have e := risk_eq hn P.pack i
  rw [hd,P.size] at e
  have a := extra_size hn P.pack i
  unfold defect at hd
  unfold S N at z u
  unfold N at v
  omega

#print axioms noFour37
end Cap37.State
