import Grid37

namespace Cap37.State
open ExtendPlane Finset
variable {P : State} (D : P.Cluster) (R : P.Groups)

/-- The row of the matching partner is the column label. -/
def col (i : Pt) := R.r (D.m i)

private lemma capClass {i : Pt} (hi : i ∈ P.U) {x y : Pt} (hx : x ∈ D.K i)
    (hy : y ∈ D.K i) (e : R.r x = R.r y) : x = y := by
  apply R.uniq i hi x _ y _ e <;> rw [D.gap i hi] <;> exact mem_insert_of_mem (by assumption)

private lemma missing {i : Pt} (hi : i ∈ P.U) {j : Pt} (hj : j ∈ D.K i) :
    col D R i ≠ R.r j := by
  intro e
  have := R.uniq i hi (D.m i) (by simp [D.gap i hi]) j
    (by rw [D.gap i hi]; exact mem_insert_of_mem hj) e
  exact D.out i hi (this.symm ▸ hj)

private lemma constCol {i : Pt} (hi : i ∈ P.U) {j : Pt} (hj : j ∈ D.K i) :
    col D R j = col D R i := by
  let L := (D.K i).image R.r
  have n : #L = 6 := (card_image_iff.mpr (fun _ hx _ hy => capClass D R hi hx hy)).trans (D.size i hi)
  have hi' : col D R i ∉ L := by
    intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    exact missing D R hi hx e.symm
  have hj' : col D R j ∉ L := by
    intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    exact missing D R (D.sub i hi hj) (by rwa [D.const i hi j hj]) e.symm
  by_contra ne
  have t := card_le_univ (insert (col D R j) (insert (col D R i) L))
  simp [card_insert_of_notMem, hi', hj', ne, n] at t

-- A row meets each six-set at most once, so has size at most seven.
private lemma rowBound {s : Line} (hs : s ⊆ P.U) {a : Fin 7}
    (h : ∀ i ∈ s, R.r i = a) (D : P.Cluster) : #s ≤ 7 := by
  have hd : (s : Set Pt).PairwiseDisjoint D.K := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hx hx'
    have e := (D.const i (hs hi) x hx).symm.trans (D.const j (hs hj) x hx')
    exact ne (capClass D R (hs hi) (D.mem i (hs hi)) (e.symm ▸ D.mem j (hs hj))
      ((h i hi).trans (h j hj).symm))
  have le := card_le_card (show s.biUnion D.K ⊆ P.U from by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact D.sub i (hs hi) hx)
  rw [card_biUnion hd, sum_congr rfl (fun i hi => D.size i (hs hi)), sum_const,
    smul_eq_mul, R.size] at le
  omega

-- Two classes missing the same row would supply twelve distinct mates in that row.
private lemma classEq {i j : Pt} (hi : i ∈ P.U) (hj : j ∈ P.U)
    (e : col D R i = col D R j) : D.K i = D.K j := by
  by_contra ne
  have hd : Disjoint (D.K i) (D.K j) := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact ne ((D.const i hi x hx).symm.trans (D.const j hj x hx'))
  let L := D.K i ∪ D.K j
  have sub : L ⊆ P.U := union_subset (D.sub i hi) (D.sub j hj)
  have hsub : L.image D.m ⊆ P.U := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact D.mate y (sub hy)
  have hrow : ∀ x ∈ L.image D.m, R.r x = col D R j := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rcases mem_union.mp hy with h|h
    · exact (constCol D R hi h).trans e
    · exact constCol D R hj h
  have b := rowBound R hsub hrow D
  have inj : Set.InjOn D.m L := by
    intro x hx y hy eq
    exact (D.invol x (sub hx)).symm.trans ((congrArg D.m eq).trans (D.invol y (sub hy)))
  rw [card_image_iff.mpr inj, show #L = 12 by
    unfold L; rw [card_union_of_disjoint hd, D.size i hi, D.size j hj]] at b
  omega

private lemma gridInj {i j : Pt} (hi : i ∈ P.U) (hj : j ∈ P.U)
    (hr : R.r i = R.r j) (hc : col D R i = col D R j) : i = j :=
  capClass D R hi (D.mem i hi) (by rw [classEq D R hi hj hc]; exact D.mem j hj) hr

private lemma gapEq {A : Line} (ha : A ∈ P.C) {i j : Pt} (hi : i ∈ A) (hj : j ∈ A)
    (e : j ∈ extra P.C i) : i = j := by
  rcases (mem_filter.mp e).2 with h|h
  · exact h.symm
  · exact ((pair_iff i j).mp h A ha hi hj).elim

private lemma colInj {A : Line} (ha : A ∈ rogue P.C) {i j : Pt} (hi : i ∈ A) (hj : j ∈ A)
    (e : col D R i = col D R j) : i = j := by
  have ui := R.sub A ha hi
  have uj := R.sub A ha hj
  apply gapEq (mem_filter.mp ha).1 hi hj
  rw [D.gap i ui, classEq D R ui uj e]
  exact mem_insert_of_mem (D.mem j uj)

private lemma disjointMate {A B : Line} (ha : A ∈ rogue P.C) (hb : B ∈ rogue P.C)
    (d : #(A ∩ B) = 0) {i : Pt} (hi : i ∈ A) (D : P.Cluster) (R : P.Groups) : D.m i ∈ B := by
  have ui := R.sub A ha hi
  have pos : 1 ≤ lost P.C i B := by
    have h := single_le_sum (s:=link P.C i) (f:=fun L => if #(L ∩ B) = 0 then (1 : ℤ) else 0)
      (by intros; split <;> norm_num) (show A ∈ link P.C i from mem_filter.mpr ⟨(mem_filter.mp ha).1, hi⟩)
    rw [ite_eq_left d] at h
    exact h
  have n := lost_eq P.pack (R.deg1 i ui) (mem_filter.mp hb).1
  by_contra out
  have sm : #(B ∩ extra P.C i) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    rw [D.gap i ui] at hx hy
    obtain ⟨hx,hkx⟩ := mem_inter.mp hx
    obtain ⟨hy,hky⟩ := mem_inter.mp hy
    have kx := (mem_insert.mp hkx).resolve_left (by rintro rfl; contradiction)
    have ky := (mem_insert.mp hky).resolve_left (by rintro rfl; contradiction)
    exact colInj D R hb hx hy ((constCol D R ui kx).trans (constCol D R ui ky).symm)
  omega

private lemma permExists (A : Line) (D : P.Cluster) (R : P.Groups) :
    ∃ p : Equiv.Perm (Fin 7), A ∈ rogue P.C → ∀ i ∈ A, p (R.r i) = col D R i := by
  by_cases ha : A ∈ rogue P.C
  · have bij (f : Pt → Fin 7) (h : ∀ i ∈ A, ∀ j ∈ A, f i = f j → i = j) :
        Function.Bijective (fun i : A => f i) := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun i j e => Subtype.ext (h i i.property j j.property e), by
        simp [P.pack.w A (mem_filter.mp ha).1]⟩
    let u := Equiv.ofBijective _ (bij R.r (R.inj A ha))
    let v := Equiv.ofBijective _ (bij (col D R) (fun _ hi _ hj => colInj D R ha hi hj))
    refine ⟨u.symm.trans v, fun _ i hi => ?_⟩
    change v (u.symm (u ⟨i,hi⟩)) = _
    rw [u.symm_apply_apply]; rfl
  · exact ⟨1, fun h => (ha h).elim⟩

private lemma rowHit {A : Line} (ha : A ∈ rogue P.C) (R : P.Groups) (a : Fin 7) :
    ∃ i ∈ A, R.r i = a := by
  have e : A.image R.r = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_iff.mpr (show Set.InjOn R.r A from fun i hi j hj => R.inj A ha i hi j hj),
      P.pack.w _ (mem_filter.mp ha).1]
    simp
  exact mem_image.mp (e.symm ▸ mem_univ a)

/-- Each rogue line is the graph of a permutation. Its disjoint partner is its
inverse, and a cycle of length one or two would force a gap on the line. -/
theorem labelGrid (D : P.Cluster) (R : P.Groups) :
    ∃ S : Finset (Equiv.Perm (Fin 7)), #S = 30 ∧
      (∀ p ∈ S, ∀ i, p (p i) ≠ i) ∧ (∀ p ∈ S, p⁻¹ ∈ S) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → #{i | p i = q i} ≤ 1 := by
  classical
  choose p onLine using fun A => permExists A D R
  have commonRow {A B : Line} (ha : A ∈ rogue P.C) (hb : B ∈ rogue P.C)
      (a : Fin 7) (h : p A a = p B a) : ∃ i ∈ A ∩ B, R.r i = a := by
    obtain ⟨i,hi,ei⟩ := rowHit ha R a
    obtain ⟨j,hj,ej⟩ := rowHit hb R a
    have e : i = j := by
      apply gridInj D R (R.sub _ ha hi) (R.sub _ hb hj) (ei.trans ej.symm)
      rw [← onLine A ha i hi, ← onLine B hb j hj, ei, ej, h]
    exact ⟨i, mem_inter.mpr ⟨hi, e.symm ▸ hj⟩, ei⟩
  have bound {A B : Line} (ha : A ∈ rogue P.C) (hb : B ∈ rogue P.C) (ne : A ≠ B) :
      #{a | p A a = p B a} ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨i,hi,ei⟩ := commonRow ha hb x (mem_filter.mp hx).2
    obtain ⟨j,hj,ej⟩ := commonRow ha hb y (mem_filter.mp hy).2
    have e := card_le_one_iff.mp (P.pack.p _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1 ne) hi hj
    exact ei.symm.trans ((congrArg R.r e).trans ej)
  refine ⟨(rogue P.C).image p, ?_, ?_, ?_, ?_⟩
  · refine (card_image_iff.mpr ?_).trans R.num
    intro A ha B hb e
    by_contra ne
    have h := bound ha hb ne
    simp [e] at h
  · intro f hf a h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hf
    obtain ⟨i,hi,rfl⟩ := rowHit ha R a
    have ui := R.sub _ ha hi
    rw [onLine A ha i hi] at h
    obtain ⟨j,hj,ej⟩ := rowHit ha R (col D R i)
    have e : j = D.m i := by
      apply gridInj D R (R.sub _ ha hj) (D.mate _ ui) ej
      rw [← onLine A ha j hj, ej, h]
      unfold col
      rw [D.invol i ui]
    have em : D.m i ∈ A := e ▸ hj
    have eq := gapEq (mem_filter.mp ha).1 hi em (by simp [D.gap i ui])
    exact D.out i ui (by rw [← eq]; exact D.mem i ui)
  · intro f hf
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hf
    obtain ⟨B,hb,d⟩ := R.disj A ha
    refine mem_image.mpr ⟨B,hb,?_⟩
    apply Equiv.ext
    intro a
    obtain ⟨i,hi,rfl⟩ := rowHit hb R a
    have em := disjointMate hb ha (by rwa [inter_comm]) hi D R
    apply (p A).injective
    rw [onLine B hb i hi]
    change p A (R.r (D.m i)) = p A ((p A).symm (R.r i))
    rw [(p A).apply_symm_apply]
    rw [onLine A ha _ em, col, D.invol _ (R.sub B hb hi)]
  · intro f hf g hg ne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hf
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hg
    exact bound ha hb (fun h => ne (congrArg p h))

end Cap37.State
