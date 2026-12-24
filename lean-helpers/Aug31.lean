import Diff31
import TD31
namespace Cap31.State
open ExtendPlane Finset
variable (P : State)

def sats (C : Finset Line) : Line := {i ∈ (univ : Finset Pt) | deg C i = 7}

/-- Remove all lines not meeting S, then complete every pencil in S. -/
theorem augment (S : Line) (sub : S ⊆ P.H)
    (agree : ∀ i ∈ S, ∀ j ∈ S, P.grp i = P.grp j → extra P.C i = extra P.C j) :
    ∃ D, Pack D ∧ S ⊆ sats D ∧ ∀ A ∈ P.C, ∀ i ∈ S, i ∈ A → A ∈ D := by
  let K := {A ∈ P.C | ∃ i ∈ S, i ∈ A}
  let F := S.image (extra P.C)
  have cross (A) (ha : A ∈ K) (B) (hb : B ∈ F) : #(A ∩ B) ≤ 1 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨ha,i,hi,ia⟩ := mem_filter.mp ha
    have l : lost P.C j A = 0 := by
      apply sum_eq_zero
      intro U hu
      apply ite_eq_right
      intro e
      obtain ⟨ub,ju⟩ := mem_filter.mp hu
      have g := P.sameGrp ub ha e (sub hj) (sub hi) ju ia
      exact (P.sameX (sub hj) (sub hi) g).mp (agree _ hj _ hi g) U (mem_filter.mpr ⟨ub,ju⟩)
        A (mem_filter.mpr ⟨ha,ia⟩) e
    have m := lost_eq P.pack ((P.hd j).mp (sub hj)) ha
    omega
  have pk : Pack (K ∪ F) := by
    constructor
    · intro A ha
      rcases mem_union.mp ha with h|h
      · exact P.pack.w _ (mem_filter.mp h).1
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact P.X7 (sub hi)
    intro A ha B hb ne
    rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with g|g
    · exact P.pack.p _ (mem_filter.mp h).1 _ (mem_filter.mp g).1 ne
    · exact cross A h B g
    · rw [inter_comm]; exact cross B g A h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp g
    rw [P.sep (sub hi) (sub hj) (fun e => ne (agree _ hi _ hj e)),card_singleton]
  have keep A (ha : A ∈ P.C) i (hi : i ∈ S) (ia : i ∈ A) : A ∈ K ∪ F :=
    mem_union_left _ (mem_filter.mpr ⟨ha,i,hi,ia⟩)
  refine ⟨_,pk,?_,keep⟩
  intro i hi
  apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
  have a : insert (extra P.C i) (link P.C i) ⊆ link (K ∪ F) i := by
    refine insert_subset (mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hi),self_extra i⟩) ?_
    intro A ha
    obtain ⟨ha,ia⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨keep _ ha _ hi ia,ia⟩
  have l := card_le_card a
  rw [card_insert_of_notMem (show extra P.C i ∉ link P.C i from fun hx =>
    P.ho _ (mem_filter.mp hx).1 (P.oX i))] at l
  have d := P.degH (sub hi)
  have u := regular hn pk i
  unfold defect at u
  change (#(link P.C i) : ℤ) = _ at d
  change 0 ≤ 7 - (#(link (K ∪ F) i) : ℤ) at u
  change (#(link (K ∪ F) i) : ℤ) = _
  omega

theorem cap {A : Line} (ha : A ∈ P.C) : #(A ∩ P.H) ≤ 3 := by
  by_contra! ht
  have agree (i) (hi : i ∈ A ∩ P.H) (j) (hj : j ∈ A ∩ P.H) (e : P.grp i = P.grp j) :
      extra P.C i = extra P.C j := by
    obtain ⟨ia,ih⟩ := mem_inter.mp hi
    obtain ⟨ja,jh⟩ := mem_inter.mp hj
    have h := P.self ih
    rw [e] at h
    have t : i = j := (mem_filter.mp (mem_inter.mp h).1).2.resolve_right fun hn =>
      (pair_iff j i).mp hn A ha ja ia
    rw [t]
  obtain ⟨D,h,s,k⟩ := P.augment _ inter_subset_right agree
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(A ∩ P.H) by omega)
  exact notFour h (k _ ha i hi (mem_inter.mp hi).1)
    (le_trans ht (card_le_card (subset_inter inter_subset_left s)))

theorem someFive (noSeven : ∀ {C : Finset Line}, Pack C → 7 ≤ #(sats C) → False) :
    ∃ i ∈ P.H, #(P.grp i) = 5 := by
  by_contra! no
  obtain ⟨D,h,s,_⟩ := P.augment P.H Subset.rfl fun i hi j hj he =>
    Classical.byContradiction fun hne => no i hi (P.fiveDiff hi hj he hne)
  have pos : 0 ≤ P.sp := by unfold sp mass; exact sum_nonneg fun _ _ => surplus_pos _ _
  have t := P.highs
  exact noSeven h (le_trans (by omega) (card_le_card s))
end Cap31.State
#print axioms Cap31.State.someFive
#print axioms Cap31.State.cap
