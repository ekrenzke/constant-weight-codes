import Pair32
namespace Cap32.State
open ExtendPlane Finset

private def Full32 (D : Finset Line) : Prop :=
  ∀ A ∈ D, ∀ B ∈ D, A ≠ B → #(A ∩ B) = 1

private theorem mzero {D : Finset Line} (h : Pack D) (e : Full32 D) {A : Line} (ha : A ∈ D) :
    miss D A = 0 := by
  have em : {B ∈ D | #(A ∩ B) = 0} = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro B hb
    by_cases eq : A = B
    · subst B; simp [h.w _ ha]
    simp [e A ha B hb eq]
  unfold miss; rw [em, card_empty]; rfl

private theorem extend32 {D : Finset Line} (h : Pack D) (e : Full32 D)
    (u : ∃ i, defect D i = 1) : ∃ F : Finset Line, Pack F ∧ Full32 F ∧ #F = #D + 1 := by
  obtain ⟨i,hd⟩ := u
  have hr : risk D i = 0 := by
    apply sum_eq_zero
    intro B hb
    simp [mzero h e hb]
  let G := extra D i
  have gs : #G = 7 := by
    have := extra_size hn h i
    unfold defect at hd; unfold G; omega
  have meet {A} (ha : A ∈ D) : #(A ∩ G) = 1 := meets h i hd hr ha
  have rev {A} (ha : A ∈ D) : #(G ∩ A) = 1 := by rw [inter_comm, meet ha]
  have gn : G ∉ D := by intro hg; have := meet hg; simp [gs] at this
  have f : Full32 (insert G D) := by
    intro A ha B hb ne
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
    · exact (ne rfl).elim
    · exact rev hb
    · exact meet ha
    · exact e _ ha _ hb ne
  refine ⟨insert G D,⟨?_, fun A ha B hb ne => (f A ha B hb ne).le⟩,f,card_insert_of_notMem gn⟩
  intro A ha
  rcases mem_insert.mp ha with rfl|ha
  · exact gs
  · exact h.w A ha

private theorem reject36 {D : Finset Line} (h : Pack D) (e : Full32 D) (hc : 36 ≤ #D) : False := by
  by_cases hb : 38 ≤ #D
  · obtain ⟨F,sub,cf⟩ := exists_subset_card_eq hb
    exact start hn ⟨fun A ha => h.w A (sub ha), fun A ha B hb => h.p A (sub ha) B (sub hb)⟩ cf
  have u : ∃ i, defect D i = 1 := by
    by_contra! he
    have non : 0 ≤ ∑ i, defect D i * (defect D i - 2) := by
      apply sum_nonneg
      intro i _
      have := regular hn h i
      rcases (he i).lt_or_gt with hi|hi
      · rw [show defect D i = 0 by omega,zero_mul]
      · exact mul_nonneg this (by omega)
    have m := moments hn h
    rw [sum_eq_zero (fun A ha => mzero h e ha)] at m
    rcases show #D = 36 ∨ #D = 37 by omega with h36|h37
    · rw [h36] at m; omega
    · rw [h37] at m; omega
  obtain ⟨F,p,f,cf⟩ := extend32 h e u
  exact reject36 p f (by omega)
termination_by 38 - #D
decreasing_by omega

variable (P : State)

-- Every line in an intersecting 35-line packing without unit defects has
-- defect sum 8. An extra from a two-element group would already cost 10:
-- five points off H, each still with positive defect after the additions.
private theorem reject35 (U F : Finset Line) (hu : U ⊆ P.C) (cf : #F = 5)
    (o : ∀ A ∈ F, P.o ∈ A) (h : Pack (U ∪ F)) (e : Full32 (U ∪ F)) (hc : #(U ∪ F) = 35)
    (small : ∃ A ∈ F, #(A ∩ P.H) = 2) : False := by
  suffices u : ∃ i, defect (U ∪ F) i = 1 by
    obtain ⟨D,p,f,cd⟩ := extend32 h e u
    exact reject36 p f (by omega)
  by_contra! fail
  have bound (i : Pt) (hi : i ∉ P.H) : 2 ≤ defect (U ∪ F) i := by
    have db : deg (U ∪ F) i ≤ deg P.C i + deg F i := by
      unfold deg
      rw [filter_union]
      have le := card_union_le {A ∈ U | i ∈ A} {A ∈ F | i ∈ A}
      have le' := card_le_card (filter_subset_filter (fun A => i ∈ A) hu)
      rw [← Nat.cast_add]; exact Nat.cast_le.mpr (le.trans (Nat.add_le_add_right le' _))
    by_cases eq : i = P.o
    · subst i
      have b := card_filter_le F (fun A => P.o ∈ A)
      have : deg F P.o ≤ 5 := by rw [← show (#F:ℤ) = 5 by omega]; exact Nat.cast_le.mpr b
      have := P.od
      unfold defect at *
      omega
    have b : #{A ∈ F | i ∈ A} ≤ 1 := by
      apply card_le_one.mpr
      intro A ha B hb
      obtain ⟨ha,ia⟩ := mem_filter.mp ha
      obtain ⟨hb,ib⟩ := mem_filter.mp hb
      by_contra ne
      have le := h.p A (mem_union_right U ha) B (mem_union_right U hb) ne
      exact eq (card_le_one.mp le i (mem_inter.mpr ⟨ia,ib⟩) P.o (mem_inter.mpr ⟨o A ha,o B hb⟩))
    have b1 : deg F i ≤ 1 := by unfold deg; exact_mod_cast b
    rw [P.hd] at hi
    have := P.ge i
    have := fail i
    unfold defect at *
    omega
  obtain ⟨A,ha,h2⟩ := small
  have a := mem_union_right U ha
  have point (i) (_ : i ∈ A) : (2:ℤ) ≤ defect (U ∪ F) i + 2 * (if i ∈ P.H then 1 else 0) := by
    have := regular hn h i
    split
    · omega
    · exact by simpa using bound i (by assumption)
  have t := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,h.w _ a,sum_add_distrib,line h a,mzero h e a,hc,
    ← mul_sum,← count,filter_mem_eq_inter,h2] at t
  omega
theorem add32 (Y T : Finset Line) (hy : Y ⊆ P.C) (yh : #Y ≤ 2) (ht : T ⊆ P.groups) (th : #T ≥ 5)
    (cover : ∀ A ∈ P.C, ∀ B ∈ P.C, #(A ∩ B) = 0 → A ∈ Y ∨ B ∈ Y)
    (safe : ∀ i ∈ P.H, P.grp i ∈ T → ∀ A ∈ P.C, i ∈ A → ∀ B ∈ P.C, #(A ∩ B) = 0 → B ∈ Y)
    (small : ∃ G ∈ T, #G = 2) : False
    := by
  -- Select one representative of each group in T.
  have sel (G : Line) (hg : G ∈ T) : ∃ i ∈ P.H, P.grp i = G := mem_image.mp (ht hg)
  choose! r rh rg using sel
  let X (G : Line) := extra P.C (r G)
  have xsize (G) (hg : G ∈ T) : #(X G) = 7 := P.X7 (rh G hg)
  have pair (G) (hg : G ∈ T) (K) (hk : K ∈ T) (ne : G ≠ K) : #(X G ∩ X K) = 1 := by
    have n : P.grp (r G) ≠ P.grp (r K) := by rw [rg G hg,rg K hk]; exact ne
    unfold X
    rw [P.sep (rh G hg) (rh K hk) n, card_singleton]
  let F := T.image X
  have cf : #F = #T := by
    apply card_image_iff.mpr
    intro G hg K hk heq
    by_contra ne
    have := pair G hg K hk ne
    rw [heq, inter_self, xsize K hk] at this
    omega
  have o (A) (ha : A ∈ F) : P.o ∈ A := by
    obtain ⟨G,_,rfl⟩ := mem_image.mp ha
    exact P.oX _
  let U := P.C \ Y
  have sub : U ⊆ P.C := sdiff_subset
  have dis : Disjoint U F := disjoint_left.mpr fun A ha hb => P.ho A (sub ha) (o A hb)
  have sz : #(U ∪ F) = 32 - #Y + #T := by
    rw [card_union_of_disjoint dis,cf,show #U = 32 - #Y by rw [show U = P.C \ Y from rfl,card_sdiff_of_subset hy,P.size]]
  have both (A) (ha : A ∈ U) (B) (hb : B ∈ F) : #(A ∩ B) = 1 := by
    obtain ⟨G,hg,rfl⟩ := mem_image.mp hb
    have z : lost P.C (r G) A = 0 := by
      apply sum_eq_zero
      intro L hl
      obtain ⟨hl,il⟩ := mem_filter.mp hl
      have n : #(L ∩ A) ≠ 0 := fun d => (mem_sdiff.mp ha).2
        (safe _ (rh G hg) (by rw [rg G hg]; exact hg) L hl il A (sub ha) d)
      exact ite_eq_right n
    have t := lost_eq P.pack ((P.hd _).mp (rh G hg)) (sub ha)
    rw [z] at t
    unfold X; omega
  have e : Full32 (U ∪ F) := by
    intro A ha B hb ne
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · have n : #(A ∩ B) ≠ 0 := fun d => (cover _ (sub ha) _ (sub hb) d).elim
        (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2
      have := P.pack.p _ (sub ha) _ (sub hb) ne
      omega
    · exact both A ha B hb
    · rw [inter_comm]; exact both B hb A ha
    · obtain ⟨G,hg,rfl⟩ := mem_image.mp ha
      obtain ⟨K,hk,rfl⟩ := mem_image.mp hb
      exact pair G hg K hk (fun he => ne (congrArg X he))
  have h : Pack (U ∪ F) := by
    refine ⟨?_,fun A ha B hb ne => (e _ ha _ hb ne).le⟩
    intro A ha
    rcases mem_union.mp ha with ha|ha
    · exact P.pack.w A (sub ha)
    obtain ⟨G,hg,rfl⟩ := mem_image.mp ha
    exact xsize G hg
  by_cases big : 36 ≤ #(U ∪ F)
  · exact reject36 h e big
  apply P.reject35 U F sub (by omega) o h e (by omega)
  obtain ⟨G,hg,h2⟩ := small
  refine ⟨X G, mem_image_of_mem _ hg, ?_⟩
  change #(P.grp (r G)) = 2
  rw [rg G hg,h2]

end Cap32.State
