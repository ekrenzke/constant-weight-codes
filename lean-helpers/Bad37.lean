import Base37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

private lemma nat43 : Fintype.card Pt = 43 := by simp [Pt]

private lemma badRisk (h : P.Bad) {i} (hi : i ∈ P.U) : 5 ≤ risk P.C i := by
  obtain ⟨j,hj,hne,hij⟩ := h i hi
  have hi' : defect P.C i = 1 := (mem_filter.mp hi).2
  have hj' : defect P.C j = 1 := (mem_filter.mp hj).2
  have hji : j ∈ extra P.C i := (mem_inter.mp (show j ∈ extra P.C i ∩ extra P.C j by rw [hij];simp)).1
  have t := cover_sum P.pack j (extra P.C i)
  have v (B : Line) (hb : B ∈ link P.C j) :
      (#(extra P.C i ∩ B) : ℤ) = 1 + lost P.C i B := by
    rw [inter_comm, lost_eq P.pack hi' (mem_filter.mp hb).1]
  rw [hij,card_pair hne,sum_congr rfl v,sum_add_distrib,sum_const,nsmul_eq_mul,
    show (#(link P.C j) : ℤ) = deg P.C j from rfl,extra_size nat43 P.pack, ite_eq_left hji] at t
  have b := sum_le_sum_of_subset_of_nonneg (show link P.C j ⊆ P.C from filter_subset _ _)
    (f:=lost P.C i) (fun _ _ _ => lost_pos _ _ _)
  rw [lost_sum] at b
  unfold defect at hi'
  norm_num at t
  linarith only [t,b,hi']

private lemma adjGe {i j} (hd : 1 ≤ defect P.C i) (hj : j ∈ extra P.C i) : 1 ≤ defect P.C j := by
  have t := regular nat43 P.pack j
  by_contra! hn
  have h := (ExtendPlane.symm _ _).mp hj
  rw [singleton_extra nat43 P.pack (show defect P.C j = 0 by omega), mem_singleton] at h
  subst j
  omega

private lemma badClosed (h : P.Bad) {i} (hi : i ∈ P.U) : extra P.C i ⊆ P.U := by
  have hi' : defect P.C i = 1 := (mem_filter.mp hi).2
  have t := P.badRisk h hi
  have k := risk_eq nat43 P.pack i
  rw [hi', P.size] at k
  have c := extra_size nat43 P.pack i
  have e := hi'; unfold defect at e
  intro j hj
  have z (x : Pt) (hx : x ∈ extra P.C i) (hn : x ∉ ({j} : Line)) : 0 ≤ defect P.C x - 1 := by
    have := P.adjGe (le_of_eq hi'.symm) hx
    omega
  have b := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hj) z
  rw [sum_singleton,sum_sub_distrib,sum_const,nsmul_eq_mul] at b
  have := P.adjGe (le_of_eq hi'.symm) hj
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

private lemma badFew (h : P.Bad) : #P.W ≤ 12 := by
  have t := moments nat43 P.pack
  have s := total nat43 P.pack
  rw [P.size] at t s
  norm_num at t s
  have e : (∑ i, defect P.C i * (defect P.C i - 1)) + ∑ A ∈ P.C, miss P.C A = 30 := by
    simp_rw [show ∀ x : ℤ, x * (x - 1) = x * (x - 2) + x by intro;ring, sum_add_distrib]
    linarith
  have pos (A : Line) (ha : A ∈ P.C) : 0 ≤ miss P.C A := by unfold miss;omega
  have ep := sum_nonneg pos
  have u : P.U.Nonempty := by
    by_contra z
    have a (i : Pt) (hi : i ∈ univ) : defect P.C i ≤ defect P.C i * (defect P.C i - 1) := by
      have hn : defect P.C i ≠ 1 := fun he => z ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
      have hp := regular nat43 P.pack i
      by_cases h0 : defect P.C i = 0
      · simp [h0]
      nlinarith [show 2 ≤ defect P.C i by omega]
    linarith [sum_le_sum a]
  obtain ⟨i,hi⟩ := u
  have ef : 5 ≤ ∑ A ∈ P.C, miss P.C A := by
    refine (P.badRisk h hi).trans (sum_le_sum ?_)
    intro A ha
    split <;> first | exact le_rfl | exact pos _ ha
  have b : ∑ j ∈ P.W, (2 : ℤ) ≤ ∑ i, defect P.C i * (defect P.C i - 1) := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
    · intro j hj
      have hn : 2 ≤ defect P.C j := (mem_filter.mp hj).2
      nlinarith
    · intro j _ _
      let x := defect P.C j
      rcases le_or_gt x 0 with h0|h0
      · exact mul_nonneg_of_nonpos_of_nonpos h0 (by change x - 1 ≤ 0;omega)
      exact mul_nonneg h0.le (by change 0 ≤ x - 1;omega)
  rw [sum_const,nsmul_eq_mul] at b
  omega

theorem badOne (h : P.Bad) : #P.V = 1 := by
  have m (i : Pt) : defect P.C i ≤ 1 := by
    by_contra! e
    have sub : extra P.C i ⊆ P.W := by
      intro j hj
      have := P.adjGe e.le hj
      have no : defect P.C j ≠ 1 := by
        intro ee
        have hj' : j ∈ P.U := mem_filter.mpr ⟨mem_univ _,ee⟩
        have : defect P.C i = 1 := (mem_filter.mp (P.badClosed h hj' ((ExtendPlane.symm _ _).mp hj))).2
        omega
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have b := (card_le_card sub).trans (P.badFew h)
    have c := extra_size nat43 P.pack i
    unfold defect at e
    omega
  have t := total nat43 P.pack
  rw [P.size] at t
  have step (i : Pt) (hi : i ∈ univ) : (if defect P.C i = 0 then (1 : ℤ) else 0) = 1 - defect P.C i := by
    have := m i
    have := regular nat43 P.pack i
    split <;> omega
  have w := sum_congr rfl step
  rw [← ExtendPlane.count, sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,nat43] at w
  unfold V
  omega

#print axioms badOne
end Cap37.State
