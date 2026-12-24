import One37
import Dich37
import V37
import Total37
import NoSeven31

open Finset ExtendPlane
namespace Cap37.State
variable (P : State)

lemma abundant : 32 ≤ #P.U := by
  have v : #P.V ≤ 6 := by
    by_contra! h
    apply Cap31.noSeven P.pack
    apply le_trans (show 7 ≤ #P.V by omega)
    apply card_le_card
    intro i hi
    have hi' : 7 - deg P.C i = 0 := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hn : Fintype.card Pt = 43 := by simp [Pt]
  have t : (86 : ℤ) ≤ 2 * #P.V + (#P.U : ℤ) + ∑ i, defect P.C i := by
    rw [V,U,ExtendPlane.count,ExtendPlane.count,mul_sum,← sum_add_distrib,← sum_add_distrib]
    calc
      (86 : ℤ) = ∑ _ : Pt, (2 : ℤ) := by simp [hn]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        have := regular hn P.pack i
        split_ifs <;> omega
  rw [total hn P.pack,P.size] at t
  omega

include P in
theorem reject : False := by
  have g := P.dich37.resolve_right (fun ⟨v,b⟩ => P.one v b)
  let S := fun A : Line => A ∩ P.U
  have few : #((rogue P.C).biUnion S) ≤ 30 := by
    by_cases h : (rogue P.C).Nonempty
    · have hv := P.vert37 g h
      have small (A) (ha : A ∈ rogue P.C) : #(S A) ≤ 5 := by
        have n := (P.shape37 g hv ha).2.1
        have sub : S A ∪ A ∩ P.W ⊆ A := union_subset inter_subset_left inter_subset_left
        have ds : Disjoint (S A) (A ∩ P.W) := by
          apply disjoint_left.mpr
          intro i hu hw
          have h1 : defect P.C i = 1 := (mem_filter.mp (mem_inter.mp hu).2).2
          have h2 : 2 ≤ defect P.C i := (mem_filter.mp (mem_inter.mp hw).2).2
          omega
        have t := card_le_card sub
        rw [card_union_of_disjoint ds,P.pack.w _ (mem_filter.mp ha).1] at t
        omega
      apply card_biUnion_le.trans
      apply (sum_le_sum small).trans
      have := P.tot37 g hv
      rw [sum_const,smul_eq_mul]
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨i,hi,out⟩ := not_subset.mp (show ¬ P.U ⊆ (rogue P.C).biUnion S from
    fun h => by have := card_le_card h; have := P.abundant; omega)
  have d : defect P.C i = 1 := (mem_filter.mp hi).2
  have r : risk P.C i = 0 := by
    apply sum_eq_zero
    intro A ha
    split
    next hai =>
      by_contra ne
      exact out (mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨ha,ne⟩,mem_inter.mpr ⟨hai,hi⟩⟩)
    next => rfl
  let G := extra P.C i
  have hn : Fintype.card Pt = 43 := by simp [Pt]
  have gs : #G = 7 := by
    have := extra_size hn P.pack i
    unfold defect at d; unfold G; omega
  have meet {A} (ha : A ∈ P.C) : #(A ∩ G) = 1 := meets P.pack i d r ha
  have rev {A} (ha : A ∈ P.C) : #(G ∩ A) = 1 := by rw [inter_comm, meet ha]
  have gn : G ∉ P.C := by intro hg; have := meet hg; simp [gs] at this
  apply ExtendPlane.start hn (C:=insert G P.C)
  · constructor
    · intro A ha
      rcases mem_insert.mp ha with rfl|ha
      · exact gs
      · exact P.pack.w A ha
    · intro A ha B hb ne
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact (ne rfl).elim
      · exact (rev hb).le
      · exact (meet ha).le
      · exact P.pack.p _ ha _ hb ne
  · rw [card_insert_of_notMem gn, P.size]

end Cap37.State

theorem Cap37.exclude37 : CWBounds.UpperBound 43 12 7 36 := by
  intro C ⟨hw,hd⟩
  by_contra hc
  obtain ⟨T,ht,ts⟩ := exists_subset_card_eq (show 37 ≤ #C by omega)
  refine Cap37.State.reject ⟨T,?_,ts⟩
  constructor
  · exact fun A ha => hw _ (ht ha)
  · intro X hx Y hy hn
    have d := hd _ (ht hx) _ (ht hy) hn
    have b := card_union_le (X \ Y) (Y \ X)
    have l := card_sdiff_add_card_inter X Y
    have r := card_sdiff_add_card_inter Y X
    rw [inter_comm] at r
    have := hw _ (ht hx)
    have := hw _ (ht hy)
    omega
