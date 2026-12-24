import Base37
import TD37

/- The local counting argument of Plane43, adapted to the case #C=37.
   We only need a bound 5 on core defect. Four or more high points force
   two core lines through every low point by notFour. -/
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

lemma p37 (hv : 4 ≤ #P.V) {i : Pt} (hi : 1 ≤ defect P.C i) :
    defect (core P.C) i ≤ 5 := by
  have hn : Fintype.card Pt = 43 := by simp [Pt]
  have ne : i ∉ P.V := by
    intro h
    have := (mem_filter.mp h).2
    omega
  have e : P.V ∩ extra (core P.C) i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,hx⟩ := mem_inter.mp hj
    have t := (ExtendPlane.symm i j).mp hx
    have hj0 : defect P.C j = 0 := (mem_filter.mp hj).2
    rw [singleton_extra hn (pack_core P.pack) (high hn P.pack hj0), mem_singleton] at t
    exact ne (t.symm ▸ hj)
  have c := cover_sum (pack_core P.pack) i P.V
  rw [e,card_empty,if_neg ne] at c
  have b : ∑ B ∈ link (core P.C) i, (#(P.V ∩ B) : ℤ) ≤
      ∑ _B ∈ link (core P.C) i, (3 : ℤ) := by
    apply sum_le_sum
    intro B hb
    rw [inter_comm]
    exact_mod_cast P.notFour B (mem_filter.mp (mem_filter.mp hb).1).1
  rw [sum_const,nsmul_eq_mul,show (#(link (core P.C) i) : ℤ) = deg (core P.C) i from rfl] at b
  unfold defect
  omega

section Obstruction
variable {α : Type} [DecidableEq α] [Fintype α] {C : Finset (Finset α)}
-- If y lies on a disjoint rogue, it has a non-neighbor of core defect ≥3 in A.
private lemma obstruction37 (hn : Fintype.card α = 43) (h : Pack C) (hp : ∀ {i}, 1 ≤ defect C i → defect (core C) i ≤ 5)
    {A B} (ha : A ∈ rogue C) (hb : B ∈ rogue C) (hab : Disjoint A B)
    {y} (hy : y ∈ B) (hall : ∀ i ∈ A ∩ extra (core C) y, defect (core C) i = 2) : False := by
  let N := extra (core C)
  let p := defect (core C)
  let S := A ∩ N y
  have yn : y ∉ A := fun h => disjoint_left.mp hab h hy
  have wa := h.w _ (mem_filter.mp ha).1
  have wb := h.w _ (mem_filter.mp hb).1
  have cs : (#S : ℤ) = p y := across h (mem_filter.mp ha).1 yn
  have Bsub : B ⊆ N y := contains h hb hy
  let R := (N y \ A) \ B
  have cr : (#R : ℤ) = 5 * p y - 6 := by
    have bsub : B ⊆ N y \ A := fun i hi => mem_sdiff.mpr ⟨Bsub hi,fun z => disjoint_left.mp hab z hi⟩
    have eq := card_sdiff_add_card_inter (N y) A
    rw [inter_comm] at eq
    have e : (#(N y) : ℤ) = 1 + 6 * p y := by
      unfold N p; rw [extra_size hn (pack_core h)]; unfold defect; ring
    rw [show R = _ from rfl,card_sdiff_of_subset bsub]
    have := card_le_card bsub
    unfold S at cs; omega
  let T := fun i => R ∩ N i
  have ct (i) (hi : i ∈ S) : 4 ≤ #(T i) := by
    obtain ⟨hia,hiy⟩ := mem_inter.mp hi
    have hin : i ∉ B := disjoint_left.mp hab hia
    have di := hall i hi
    have g : (#(N y ∩ N i) : ℤ) = 6 + p y := overlap hn h (fun e => hin (e.symm ▸ hy)) hiy di
    have e : (#(B ∩ N i) : ℤ) = 2 := (across h (mem_filter.mp hb).1 hin).trans di
    have sub : N y ∩ N i ⊆ (S ∪ (B ∩ N i)) ∪ T i := by
      intro j hj; simp only [T,S,R,mem_inter,mem_sdiff,mem_union] at *; tauto
    have := (card_le_card sub).trans (card_union_le _ _)
    have := card_union_le S (B ∩ N i)
    omega
  have dis : (S : Set α).PairwiseDisjoint T := by
    intro i hi j hj ne
    have ai := (mem_inter.mp hi).1
    have aj := (mem_inter.mp hj).1
    have syi : y ∈ N i := (symm i y).mpr (mem_inter.mp hi).2
    have syj : y ∈ N j := (symm j y).mpr (mem_inter.mp hj).2
    have sub : insert y A ⊆ N j ∩ N i := insert_subset (mem_inter.mpr ⟨syj,syi⟩)
      (subset_inter (contains h ha aj) (contains h ha ai))
    have c : (#(N j ∩ N i) : ℤ) = 8 := by
      rw [show N = _ from rfl,overlap hn h ne (contains h ha aj ai) (hall i hi),hall j hj]; norm_num
    have e := eq_of_subset_of_card_le sub (by rw [card_insert_of_notMem yn]; omega)
    apply disjoint_left.mpr
    intro z zi zj
    have m : z ∈ insert y A := by rw [e]; exact mem_inter.mpr ⟨(mem_inter.mp zj).2,(mem_inter.mp zi).2⟩
    have zR := (mem_inter.mp zi).1
    rcases mem_insert.mp m with rfl|m
    · exact (mem_sdiff.mp zR).2 hy
    exact (mem_sdiff.mp (mem_sdiff.mp zR).1).2 m
  have sub : S.biUnion T ⊆ R := biUnion_subset.mpr (fun i _ => inter_subset_left)
  have a := card_le_card sub
  rw [card_biUnion dis] at a
  have b := (sum_le_sum ct).trans a
  rw [sum_const, smul_eq_mul] at b
  have d : p y ≤ 5 := hp (low hn h hb hy).1
  omega

private lemma heavy_of_p (hn : Fintype.card α = 43) (h : Pack C) (hp : ∀ {i}, 1 ≤ defect C i → defect (core C) i ≤ 5)
    {A} (ha : A ∈ rogue C) : 7 ≤ ∑ i ∈ heavy C A, defect (core C) i := by
  obtain ⟨B,hb,hab⟩ := opposite h ha
  let T := fun i => B ∩ extra (core C) i
  have sub : B ⊆ (heavy C A).biUnion T := by
    intro y hy
    by_contra ne
    apply obstruction37 hn h hp ha hb hab hy
    intro i hi
    obtain ⟨hia,hiy⟩ := mem_inter.mp hi
    have := (low hn h ha hia).2
    by_contra hne
    exact ne (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hia,by omega⟩,mem_inter.mpr ⟨hy,(symm i y).mpr hiy⟩⟩)
  have t := (card_le_card sub).trans card_biUnion_le
  rw [h.w _ (mem_filter.mp hb).1] at t
  have u : (7 : ℤ) ≤ ∑ i ∈ heavy C A, (#(T i) : ℤ) := by exact_mod_cast t
  exact u.trans_eq (sum_congr rfl fun i hi => across h (mem_filter.mp hb).1
    (disjoint_left.mp hab (mem_filter.mp hi).1))

end Obstruction

theorem heavy37 (hv : 4 ≤ #P.V) {A : Line} (ha : A ∈ rogue P.C) :
    7 ≤ ∑ i ∈ heavy P.C A, defect (core P.C) i :=
  heavy_of_p (by simp [Pt]) P.pack (P.p37 hv) ha

#print axioms heavy37
end Cap37.State
