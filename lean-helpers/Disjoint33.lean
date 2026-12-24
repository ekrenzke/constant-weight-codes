import Stats33
open Finset
namespace P33.Design
variable (P : Design)

private theorem dHigh {p} (hp : p ∈ P.high) : P.d p = 0 := by
  simpa [high, low] using hp

-- Of the six rows through p, only the mate Y can miss the pure row X.
private theorem gapsTo {X Y : Row} (hx : X ∈ P.pure) (h : Disjoint (P.R X) (P.R Y))
    {p} (hp : p ∈ P.high) (hpX : p ∉ P.R X) :
    (P.gap p ∩ P.R X).card = if p ∈ P.R Y then 1 else 0 := by
  have ha : (P.away X).card ≤ 1 := by
    rw [P.away_card, sum_eq_zero (fun i hi => P.dHigh ((mem_filter.mp hx).2 hi))]
    decide
  let F (i : Pt) := P.T p ∩ P.T i
  have hd : (↑(P.R X) : Set Pt).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro z hz hw
    have hn : z ≠ X := by
      rintro rfl
      exact hpX ((P.inc z p).mpr (mem_inter.mp hz).1)
    exact hij (card_le_one.mp (P.lin z X hn) _ (mem_inter.mpr
      ⟨(P.inc z i).mpr (mem_inter.mp hz).2, hi⟩) _ (mem_inter.mpr
      ⟨(P.inc z j).mpr (mem_inter.mp hw).2, hj⟩))
  have he : (P.R X).biUnion F = (P.T p).erase Y := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hz
      refine mem_erase.mpr ⟨?_,(mem_inter.mp ht).1⟩
      rintro rfl
      exact disjoint_left.mp h hi ((P.inc z i).mpr (mem_inter.mp ht).2)
    · intro hz
      have hm : ¬Disjoint (P.R X) (P.R z) := fun e =>
        (mem_erase.mp hz).1 (card_le_one.mp ha _ (mem_filter.mpr ⟨mem_univ _,e⟩)
          _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      obtain ⟨i,hi,hz'⟩ := not_disjoint_iff.mp hm
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨(mem_erase.mp hz).2,(P.inc z i).mp hz'⟩⟩
  have hc i (hi : i ∈ P.R X) : (F i).card + (if i ∈ P.gap p then 1 else 0) = 1 := by
    have hn : p ≠ i := by rintro rfl; contradiction
    by_cases hg : Disjoint (P.T p) (P.T i)
    · simp [gap, hn, hg, F, disjoint_iff_inter_eq_empty.mp hg]
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hg
    have hh := card_pos.mpr (show (F i).Nonempty from ⟨z,mem_inter.mpr ⟨hz,hz'⟩⟩)
    have hu : (F i).card ≤ 1 := P.dualLin _ _ hn
    simp [gap, hg]; omega
  have hs := sum_congr rfl hc
  rw [sum_add_distrib, ← card_biUnion hd, he, ← sum_filter, sum_const, sum_const,
    P.row, show (P.R X).filter (· ∈ P.gap p) = P.gap p ∩ P.R X by ext; simp [and_comm]] at hs
  simp only [smul_eq_mul,mul_one] at hs
  have ht := P.dHigh hp
  unfold d at ht
  have := P.col p
  split
  · next e => rw [card_erase_of_mem ((P.inc _ _).mp e)] at hs; omega
  · next e => rw [erase_eq_of_notMem (mt (P.inc _ _).mpr e)] at hs; omega

private theorem hasMate {X Y : Row} (hy : Y ∈ P.pure) (hx : X ∈ P.pure)
    (h : Disjoint (P.R X) (P.R Y)) (x) (hX : x ∈ P.R X) :
    ∃ y ∈ P.R Y, ∀ z ∈ P.R Y, z ∈ P.gap x ↔ z = y := by
  have hc := P.gapsTo hy h.symm ((mem_filter.mp hx).2 hX) (disjoint_left.mp h hX)
  simp only [hX,ite_true] at hc
  obtain ⟨y,he⟩ := card_eq_one.mp hc
  refine ⟨y,(mem_inter.mp (he.symm ▸ mem_singleton_self y : y ∈ P.gap x ∩ P.R Y)).2,?_⟩
  intro z hz
  simpa [hz] using (show z ∈ P.gap x ∩ P.R Y ↔ z ∈ ({y} : Finset Pt) by rw [he])

private theorem mateLabels {X Y : Row} (hx : X ∈ P.pure) (hy : Y ∈ P.pure)
    (h : Disjoint (P.R X) (P.R Y)) (a : Fin 6 ≃ ↥(P.R X)) :
    ∃ b : Fin 6 ≃ ↥(P.R Y), ∀ i, (b i).val ∈ P.gap (a i) := by
  choose y hy' he using fun i => P.hasMate hy hx h _ (a i).property
  let b : Fin 6 → ↥(P.R Y) := fun i => ⟨y i,hy' i⟩
  have hm (i) : (b i).val ∈ P.gap (a i) := (he i _ (hy' i)).mpr rfl
  have hb : Function.Injective b := by
    intro i j hij
    obtain ⟨x,_,hu⟩ := P.hasMate hx hy h.symm _ (b i).property
    apply a.injective
    apply Subtype.ext
    apply ((hu _ (a i).property).mp ((P.symm_gap _ _).mp (hm i))).trans
    exact ((hu _ (a j).property).mp ((P.symm_gap _ _).mp (hij.symm ▸ hm j))).symm
  exact ⟨Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card ..).mpr
    ⟨hb,by simp [P.row]⟩),hm⟩

private theorem transRows {X Y : Row} (hx : X ∈ P.pure) (h : Disjoint (P.R X) (P.R Y))
    (a : Fin 6 ≃ ↥(P.R X)) {p} (hp : p ∈ P.high) (hpX : p ∉ P.R X) (hpY : p ∉ P.R Y) :
    ∃ t : Fin 6 ≃ ↥(P.T p), ∀ i, (t i).val ∈ P.T (a i) := by
  have hz := P.gapsTo hx h hp hpX
  simp only [hpY,ite_false,card_eq_zero] at hz
  have he (i) : ¬Disjoint (P.T p) (P.T (a i)) := by
    intro e
    have hn : p ≠ (a i).val := fun u => hpX (u.symm ▸ (a i).property)
    have hg : (a i).val ∈ P.gap p := mem_filter.mpr ⟨mem_univ _,hn,e⟩
    have : (a i).val ∈ P.gap p ∩ P.R X := mem_inter.mpr ⟨hg,(a i).property⟩
    simp [hz] at this
  choose z hz1 hz2 using fun i => not_disjoint_iff.mp (he i)
  let t : Fin 6 → ↥(P.T p) := fun i => ⟨z i,hz1 i⟩
  have ht : Function.Injective t := by
    intro i j hij
    have hh : z i = z j := congrArg Subtype.val hij
    have hn : z i ≠ X := by
      intro h'
      exact hpX ((P.inc X p).mpr (h' ▸ hz1 i))
    exact a.injective (Subtype.ext (card_le_one.mp (P.lin (z i) X hn) _
      (mem_inter.mpr ⟨(P.inc _ _).mpr (hz2 i),(a i).property⟩) _
      (mem_inter.mpr ⟨(P.inc _ _).mpr (hh.symm ▸ hz2 j),(a j).property⟩)))
  have hd := P.dHigh hp
  unfold d at hd
  have := P.col p
  exact ⟨Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card ..).mpr
    ⟨ht,by simp; omega⟩),hz2⟩

set_option maxHeartbeats 800000 in
theorem disjointPure
    (hc : ∀ (f : Fin 15 → Equiv.Perm (Fin 6)), (∀ i x, f i x ≠ x) →
      (∀ i j, i ≠ j → ∀ x y, f i x = f j x → f i y = f j y → x = y) →
      (∀ i, (univ.filter (fun j => ∀ x, f i x ≠ f j x)).card ≤ 2) → False)
    (X Y : Row) (hx : X ∈ P.pure) (hy : Y ∈ P.pure) (h : Disjoint (P.R X) (P.R Y)) : False := by
  let S := P.high \ (P.R X ∪ P.R Y)
  have hs : 15 ≤ S.card := by
    have hu := card_union_le (P.R X) (P.R Y)
    rw [P.row,P.row] at hu
    have hh : P.high.card = 33 - P.low.card := by rw [high,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := le_card_sdiff (P.R X ∪ P.R Y) (P.high)
    have := P.low_card
    unfold S
    omega
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hs
  let e : Fin 15 ≃ ↥A := Fintype.equivOfCardEq (by simp [ha])
  let p (i) := (e i).val
  have ip : Function.Injective p := fun _ _ eq => e.injective (Subtype.ext eq)
  have hp (i) : p i ∈ P.high ∧ p i ∉ P.R X ∧ p i ∉ P.R Y := by
    simpa [S,p] using hA (e i).property
  let a : Fin 6 ≃ ↥(P.R X) := Fintype.equivOfCardEq (by simp [P.row])
  obtain ⟨b,hb⟩ := P.mateLabels hx hy h a
  choose t ht using fun i => P.transRows hx h a (hp i).1 (hp i).2.1 (hp i).2.2
  choose u hu using fun i => P.transRows hy h.symm b (hp i).1 (hp i).2.2 (hp i).2.1
  let f (i) := (t i).trans (u i).symm
  let z (i x) := (t i x).val
  have hz (i x) : z i x ∈ P.T (p i) := (t i x).property
  have hz' (i x) : z i x ∈ P.T (b (f i x)) := by
    have := hu i (f i x)
    rw [show u i (f i x) = t i x from (u i).apply_symm_apply _] at this
    exact this
  have fn (i x) : f i x ≠ x := by
    intro hi
    have hy' := hz' i x
    rw [hi] at hy'
    exact disjoint_left.mp (mem_filter.mp (hb x)).2.2 (ht i x) hy'
  have iffCell (i j x) : f i x = f j x ↔ z i x = z j x := by
    constructor
    · intro h'
      have hn : (a x).val ≠ (b (f i x)).val := fun he => disjoint_left.mp h (a x).property
        (he.symm ▸ (b (f i x)).property)
      exact card_le_one.mp (P.dualLin _ _ hn) _ (mem_inter.mpr ⟨ht i x,hz' i x⟩) _
        (mem_inter.mpr ⟨ht j x,h'.symm ▸ hz' j x⟩)
    · intro he
      have hn : z i x ≠ Y := fun eq => (hp i).2.2 ((P.inc Y _).mpr (eq ▸ hz i x))
      exact b.injective (Subtype.ext (card_le_one.mp (P.lin _ _ hn) _
        (mem_inter.mpr ⟨(P.inc _ _).mpr (hz' i x),(b _).property⟩) _
        (mem_inter.mpr ⟨(P.inc _ _).mpr (he.symm ▸ hz' j x),(b _).property⟩)))
  apply hc f fn
  · intro i j hij x y hx' hy'
    have hz2 (k) (hk : f i k = f j k) : z i k ∈ P.T (p i) ∩ P.T (p j) :=
      mem_inter.mpr ⟨hz i k, ((iffCell i j k).mp hk).symm ▸ hz j k⟩
    exact (t i).injective (Subtype.ext (card_le_one.mp (P.dualLin _ _ (ip.ne hij))
      _ (hz2 x hx') _ (hz2 y hy')))
  intro i
  rw [← card_image_of_injective _ ip, ← show (P.gap (p i)).card = 2 by
    rw [P.gap_card, P.dHigh (hp i).1]]
  apply card_le_card
  intro q hq
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  have hne := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _,ip.ne (fun e' => hne 0 (by rw [e'])),disjoint_left.mpr ?_⟩
  intro r h1 h2
  obtain ⟨x,hx'⟩ := (t i).surjective ⟨r,h1⟩
  obtain ⟨y,hy'⟩ := (t j).surjective ⟨r,h2⟩
  have hi : z i x = r := congrArg Subtype.val hx'
  have hj' : z j y = r := congrArg Subtype.val hy'
  have hn : r ≠ X := fun eq => (hp i).2.1 ((P.inc X _).mpr (eq ▸ h1))
  have he : x = y := a.injective (Subtype.ext (card_le_one.mp (P.lin _ _ hn) _
    (mem_inter.mpr ⟨(P.inc _ _).mpr (hi ▸ ht i x),(a x).property⟩) _
    (mem_inter.mpr ⟨(P.inc _ _).mpr (hj' ▸ ht j y),(a y).property⟩)))
  subst y
  exact hne x ((iffCell i j x).mpr (hi.trans hj'.symm))
end P33.Design
#print axioms P33.Design.disjointPure
