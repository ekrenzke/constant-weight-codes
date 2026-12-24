import Grid37

namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

-- The seven core lines through the unique full point partition the
-- remaining 42 points into sixes. Each closed gap neighborhood meets
-- every one of these lines just once, as does each non-core line.
noncomputable def groups (hv : #P.V = 1) : P.Groups := by
  classical
  apply Classical.choice
  have hn : Fintype.card Pt = 43 := by simp [Pt]
  obtain ⟨z,hz⟩ := card_eq_one.mp hv
  have hz0 : defect P.C z = 0 := (mem_filter.mp (show z ∈ P.V by simp [hz])).2
  have bound : ∀ i ∈ (univ.erase z), (1:ℤ) ≤ defect P.C i := by
    intro i hi
    have := regular hn P.pack i
    have nz : defect P.C i ≠ 0 := by
      intro e
      have h : i ∈ P.V := mem_filter.mpr ⟨mem_univ _, e⟩
      exact (mem_erase.mp hi).1 (mem_singleton.mp (hz ▸ h))
    omega
  have sz : #(univ.erase z) = 42 := by simp [Pt]
  have one : ∀ i ∈ univ.erase z, 1 = defect P.C i := by
    apply (sum_eq_sum_iff_of_le bound).mp
    have eq := sum_erase_add (univ : Finset Pt) (defect P.C) (mem_univ z)
    rw [total hn P.pack, hz0, P.size] at eq
    rw [sum_const,sz,nsmul_eq_mul]; omega
  have hu : P.U = univ.erase z := by
    ext i
    by_cases hi : i = z
    · subst i; simp [U,hz0]
    · simp [U,hi,(one i (mem_erase.mpr ⟨hi,mem_univ _⟩)).symm]
  have sub : ∀ A ∈ rogue P.C, A ⊆ P.U := by
    intro A ha i hi
    have t := (low hn P.pack ha hi).1
    rw [hu]
    exact mem_erase.mpr ⟨by rintro rfl; omega,mem_univ _⟩
  have co : core P.C = link P.C z := by
    ext A
    simp only [core,link,mem_filter]
    constructor
    · rintro ⟨ha,h0⟩
      refine ⟨ha,?_⟩
      by_contra n
      have hs := line P.pack ha
      have e : ∑ i ∈ A, defect P.C i = ∑ _ ∈ A, (1:ℤ) := by
        apply sum_congr rfl
        intro i hi
        exact (one i (mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩)).symm
      rw [e,sum_const,P.pack.w A ha,nsmul_eq_mul,P.size,h0] at hs
      omega
    · rintro ⟨ha,hza⟩
      exact ⟨ha,by_contra fun h => by
        have := (low hn P.pack (show A ∈ rogue P.C from mem_filter.mpr ⟨ha,h⟩) hza).1
        omega⟩
  have cc : #(core P.C) = 7 := by
    rw [co]; unfold defect deg at hz0; unfold link; omega
  have nr : #(rogue P.C) = 30 := by
    have e := card_filter_add_card_filter_not (s:=P.C) (fun A => miss P.C A = 0)
    change #(core P.C) + #(rogue P.C) = #P.C at e
    rw [P.size,cc] at e; omega
  have cov (x : Pt) : ∃ A : ↥(core P.C), x ∈ (A:Line) := by
    by_cases h : x = z
    · subst x
      obtain ⟨A,ha⟩ := card_pos.mp (show 0 < #(core P.C) by omega)
      exact ⟨⟨A,ha⟩,(mem_filter.mp (show A ∈ link P.C z by rwa [← co])).2⟩
    by_contra! n
    have e : x ∈ extra P.C z := mem_filter.mpr ⟨mem_univ _,Or.inr ((pair_iff z x).mpr (by
      intro B hb hzB
      exact n ⟨B, by rw [co]; exact mem_filter.mpr ⟨hb,hzB⟩⟩))⟩
    rw [singleton_extra hn P.pack hz0] at e
    exact h (mem_singleton.mp e)
  choose group belongs using cov
  refine ⟨?_⟩
  let enum := Finset.equivFinOfCardEq cc
  refine ⟨fun i => enum (group i),?_,nr,sub,?_,?_,fun _ hi => (mem_filter.mp hi).2,hu ▸ sz⟩
  · intro i hi x hx y hy he
    have hg := enum.injective he
    let A : Line := group x
    have ha : A ∈ core P.C := (group x).property
    have ha' := (mem_filter.mp ha).1
    have hy' : y ∈ A := by change y ∈ (group x : Line); rw [hg]; exact belongs y
    have hl : lost P.C i A = 0 := by
      apply sum_eq_zero; intro B hb
      have hb' := (mem_filter.mp hb).1
      suffices #(B ∩ A) ≠ 0 from ite_eq_right this
      by_cases eq : B = A
      · subst B; simp [P.pack.w A ha']
      · rw [core_hit P.pack hb' ha eq]; decide
    have e := lost_eq P.pack (show defect P.C i = 1 from (mem_filter.mp hi).2) ha'
    rw [hl] at e
    exact card_le_one_iff.mp (show #(A ∩ extra P.C i) ≤ 1 by omega)
      (mem_inter.mpr ⟨belongs x,hx⟩) (mem_inter.mpr ⟨hy',hy⟩)
  · intro A ha x hx y hy he
    have hg := enum.injective he
    have hB := (group x).property
    have hy' : y ∈ (group x : Line) := by rw [hg]; exact belongs y
    have ne : A ≠ (group x : Line) := by
      intro h
      rw [← h] at hB
      exact (mem_filter.mp ha).2 (mem_filter.mp hB).2
    exact card_le_one_iff.mp (P.pack.p _ (mem_filter.mp ha).1 _ (mem_filter.mp hB).1 ne)
      (mem_inter.mpr ⟨hx,belongs x⟩) (mem_inter.mpr ⟨hy,hy'⟩)
  · intro A ha
    obtain ⟨B,hb,hd⟩ := opposite P.pack ha
    exact ⟨B,hb,card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hd)⟩

end Cap37.State
