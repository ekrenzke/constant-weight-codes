import Dual33
import Stats33
open Finset
namespace P33
namespace Design
variable (P : Design)
private theorem twoHigh : ∃ x ∈ P.high, ∃ y ∈ P.high, y ∈ P.gap x := by
  by_contra! hn
  have hh : 27 ≤ P.high.card := by
    have := P.low_card
    simp [high, card_sdiff_of_subset (subset_univ P.low), Pt]; omega
  have he : ∑ x ∈ P.high, (P.gap x).card = 2 * P.high.card := by
    have h x (hx : x ∈ P.high) : (P.gap x).card = 2 := by
      simp [high,low] at hx
      simp [P.gap_card, hx]
    rw [sum_congr rfl h]; simp [mul_comm]
  have ht := sum_le_sum_of_subset (f := P.d) (subset_univ P.low)
  rw [P.total] at ht
  have hl : ∑ y ∈ P.low, (P.gap y).card ≤ 42 := by
    simp_rw [P.gap_card, sum_add_distrib, ← mul_sum]
    simp only [sum_const, smul_eq_mul]
    have := P.low_card
    omega
  have hc : ∑ x ∈ P.high, (P.gap x).card ≤ ∑ y ∈ P.low, (P.gap y).card := by
    calc
      _ = ∑ x ∈ P.high, ∑ y ∈ P.low, if y ∈ P.gap x then 1 else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [← card_filter]
        congr 1
        ext y
        exact ⟨fun h => mem_filter.mpr ⟨by by_contra h'; exact hn x hx y (mem_sdiff.mpr ⟨mem_univ _,h'⟩) h,h⟩,
          fun h => (mem_filter.mp h).2⟩
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun y _ => ?_
        rw [← card_filter]
        exact card_le_card (fun x hx => (P.symm_gap _ _).mp (mem_filter.mp hx).2)
  omega

private theorem axis {x y : Pt} (hx : x ∈ P.high) (hy : y ∈ P.gap x) :
    ∃ (a : Pt) (f : F → Row) (g : Pt → F), x ≠ a ∧ y ≠ a ∧ Disjoint (P.T x) (P.T a) ∧
    (P.T x).card = 6 ∧ (∀ k, f k ∈ P.T x) ∧
    ∀ i, i ≠ x → i ≠ y → i ≠ a → f (g i) ∈ P.T i := by
  have hd : P.d x = 0 := by simpa [high,low] using hx
  have hc : (P.T x).card = 6 := by unfold d at hd; have := P.col x; omega
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < ((P.gap x).erase y).card by
    rw [card_erase_of_mem hy,P.gap_card,hd]; decide)
  obtain ⟨hay,ha⟩ := mem_erase.mp ha
  have hxy := (mem_filter.mp hy).2.1
  have hxa := (mem_filter.mp ha).2
  have he : P.gap x = {y,a} := by
    symm; refine eq_of_subset_of_card_le (by simp [insert_subset_iff,hy,ha]) ?_
    simp [P.gap_card,hd,hay.symm]
  let e := equivFinOfCardEq hc
  let f (k : F) : Row := (e.symm k).val
  have H (i : Pt) : ∃ k, i ≠ x → i ≠ y → i ≠ a → f k ∈ P.T i := by
    by_cases hi : i ≠ x ∧ i ≠ y ∧ i ≠ a
    · have hm : ¬Disjoint (P.T x) (P.T i) := by
        intro h
        have : i ∈ P.gap x := mem_filter.mpr ⟨mem_univ _, hi.1.symm,h⟩
        simp [he,hi.2.1,hi.2.2] at this
      obtain ⟨r,hr,hr'⟩ := not_disjoint_iff.mp hm
      refine ⟨e ⟨r,hr⟩,fun _ _ _ => ?_⟩
      simpa [f] using hr'
    · exact ⟨0,fun e h j => (hi ⟨e,h,j⟩).elim⟩
  choose g hg using H
  exact ⟨a,f,g,hxa.1,hay.symm,hxa.2,hc,fun k => (e.symm k).property,hg⟩
private theorem small (s : Finset Pt) (g : Pt → F) :
    6 ≤ (univ \ s.image g).card + s.card := by
  rw [card_sdiff_of_subset (subset_univ _)]
  have h : (s.image g).card ≤ s.card := card_image_le
  simp [F]; omega

private theorem less (O : Finset Row) {a : Pt} {r : Row} (hr : r ∈ P.T a) (hr' : r ∉ O) :
    15 ≤ (O \ P.T a).card + (20 - O.card) := by
  have hle : (O ∩ P.T a).card ≤ ((P.T a).erase r).card := by
    apply card_le_card; intro i hi
    obtain ⟨h,h'⟩ := mem_inter.mp hi
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,h'⟩
  rw [card_erase_of_mem hr] at hle
  have := P.col a
  have h := card_sdiff_add_card_inter O (P.T a)
  omega
end Design

set_option maxHeartbeats 2000000 in
/-- Choose disjoint high pencils. Their joint incidence embeds 29 or 30
points into the cells of a six-by-six board. The other twenty rows induce
nonattacking rook placements; keep full placements, and those missing only
the exceptional point of the first pencil. -/
theorem dualOf (P : Design) : Nonempty Dual := by
  classical
  obtain ⟨x,hx,y,hy,h⟩ := P.twoHigh
  obtain ⟨hxy,hdis⟩ := (mem_filter.mp h).2
  obtain ⟨a,f,u,xa,ya,da,cx,fx,fu⟩ := P.axis hx h
  obtain ⟨b,g,v,yb,xb,db,cy,gy,gv⟩ := P.axis hy ((P.symm_gap _ _).mp h)
  let U := (((univ.erase x).erase y).erase a).erase b
  have mem (i : Pt) : i ∈ U ↔ i ≠ b ∧ i ≠ a ∧ i ≠ y ∧ i ≠ x := by simp [U]
  let p (i : Pt) : Cell := (u i,v i)
  have hu (i) (hi : i ∈ U) : i ∈ P.R (f (u i)) := by
    obtain ⟨_,e,r,s⟩ := (mem i).mp hi
    exact (P.inc _ _).mpr (fu _ s r e)
  have hv (i) (hi : i ∈ U) : i ∈ P.R (g (v i)) := by
    obtain ⟨e,_,r,s⟩ := (mem i).mp hi
    exact (P.inc _ _).mpr (gv _ r s e)
  have hp : Set.InjOn p (↑U : Set Pt) := by
    intro i hi j hj he
    obtain ⟨eu,ev⟩ := Prod.mk.inj he
    exact card_le_one.mp (P.lin (f (u i)) (g (v i)) (fun eq =>
      disjoint_left.mp hdis (fx _) (eq.symm ▸ gy _))) _
      (mem_inter.mpr ⟨hu _ hi,hv _ hi⟩) _ (by rw [eu,ev]; exact mem_inter.mpr ⟨hu _ hj,hv _ hj⟩)
  let M := univ \ U.image p
  have cm : M.card = if a = b then 6 else 7 := by
    unfold M
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injOn hp]
    have hc : (((univ.erase x).erase y).erase a).card = 30 := by
      rw [card_erase_of_mem (by simp [xa.symm,ya.symm]), card_erase_of_mem (by simp [hxy.symm]),
        card_erase_of_mem (mem_univ _)]
      simp [Pt]
    by_cases hab : a = b
    · rw [ite_eq_left hab]
      unfold U; rw [← hab, erase_idem, hc]; simp [Cell,F]
    · rw [ite_eq_right hab]
      unfold U; rw [card_erase_of_mem (by simp [yb.symm,xb.symm,Ne.symm hab]),hc]; simp [Cell,F]
  have mr (k : F) : ∃ j, (k,j) ∈ M := by
    let s := (P.R (f k)).erase x
    have hs : s.card = 5 := by unfold s; rw [card_erase_of_mem ((P.inc _ _).mpr (fx k)),P.row]
    have := Design.small s v
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ \ s.image v).card by omega)
    refine ⟨j,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    intro h'
    obtain ⟨i,hi,e⟩ := mem_image.mp h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (mem_sdiff.mp hj).2 (mem_image.mpr ⟨_,mem_erase.mpr ⟨((mem i).mp hi).2.2.2,hu i hi⟩,rfl⟩)
  have mc (k : F) : ∃ j, (j,k) ∈ M := by
    let s := (P.R (g k)).erase y
    have hs : s.card = 5 := by unfold s; rw [card_erase_of_mem ((P.inc _ _).mpr (gy k)),P.row]
    have := Design.small s u
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ \ s.image u).card by omega)
    refine ⟨j,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    intro h'
    obtain ⟨i,hi,e⟩ := mem_image.mp h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (mem_sdiff.mp hj).2 (mem_image.mpr ⟨_,mem_erase.mpr ⟨((mem i).mp hi).2.2.1,hv i hi⟩,rfl⟩)
  have twice (hc : M.card = 7) : ∃ r s, r ≠ s ∧ (r,v a) ∈ M ∧ (s,v a) ∈ M := by
    have hab : a ≠ b := by intro e; simp [e] at cm; omega
    let t := ((P.R (g (v a))).erase y).erase a
    have ht : t.card = 4 := by
      unfold t
      rw [card_erase_of_mem (mem_erase.mpr ⟨ya.symm,(P.inc _ _).mpr (gv _ ya.symm xa.symm hab)⟩),
        card_erase_of_mem ((P.inc _ _).mpr (gy _)),P.row]
    have := Design.small t u
    have hsub (i) (hi : i ∈ univ \ t.image u) : (i,v a) ∈ M := by
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro h'
      obtain ⟨z,hz,e⟩ := mem_image.mp h'
      obtain ⟨rfl,e'⟩ := Prod.mk.inj e
      obtain ⟨_,e1,e2,_⟩ := (mem z).mp hz
      exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨z,mem_erase.mpr ⟨e1,mem_erase.mpr
        ⟨e2,by rw [← e']; exact hv _ hz⟩⟩,rfl⟩)
    obtain ⟨r,hr,s,hs,hne⟩ := one_lt_card.mp (show 1 < (univ \ t.image u).card by omega)
    exact ⟨r,s,hne,hsub _ hr,hsub _ hs⟩
  let O := univ \ (P.T x ∪ P.T y)
  have co : O.card = 20 := by
    unfold O
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hdis,cx,cy]
    simp [Row]
  let L := O \ P.T b
  let S := L \ P.T a
  let B := L ∩ P.T a
  have cs : (if a = b then 14 ≤ S.card else 10 ≤ S.card ∧ 15 ≤ S.card + B.card) := by
    split
    · next e =>
        have he : S = O \ P.T b := by ext; simp [S,L,e]
        rw [he]
        have ht := card_sdiff_add_card O (P.T b)
        have ho := card_le_card (show O ⊆ O ∪ P.T b from subset_union_left)
        have := P.col b; omega
    · next e =>
        have hl : 15 ≤ L.card := by
          have := P.less O (fu _ xb.symm yb.symm (Ne.symm e)) (fun h' =>
            (mem_sdiff.mp h').2 (mem_union_left _ (fx _)))
          unfold L; omega
        have ha := P.less L (gv _ ya.symm xa.symm e) (fun h' =>
          (mem_sdiff.mp (mem_sdiff.mp h').1).2 (mem_union_right _ (gy _)))
        have he : S.card + B.card = L.card := card_sdiff_add_card_inter _ _
        exact ⟨by unfold S; omega, by omega⟩
  have out (r) (hr : r ∈ L) : r ∉ P.T x ∧ r ∉ P.T y ∧ r ∉ P.T b := by simp [L,O] at hr; tauto
  let C (r) := P.R r ∩ U
  let E (r) := (C r).image p
  have sub (r) : C r ⊆ U := inter_subset_right
  have ce (r) (hr : r ∈ L) : (E r).card = if r ∈ P.T a then 5 else 6 := by
    have hf : C r = (P.R r).erase a := by
      ext i
      rw [show C r = _ from rfl,mem_inter,mem,mem_erase]
      obtain ⟨o1,o2,o3⟩ := out r hr
      refine ⟨fun h' => ⟨h'.2.2.1,h'.1⟩,fun h' => ⟨h'.2,?_,h'.1,?_,?_⟩⟩
      · exact fun e => o3 ((P.inc _ _).mp (e ▸ h'.2))
      · exact fun e => o2 ((P.inc _ _).mp (e ▸ h'.2))
      · exact fun e => o1 ((P.inc _ _).mp (e ▸ h'.2))
    unfold E
    rw [card_image_of_injOn (hp.mono (sub r)), hf]
    split
    · next h' => rw [card_erase_of_mem ((P.inc _ _).mpr h'),P.row]
    · next h' => rw [erase_eq_of_notMem (mt (P.inc _ _).mp h'),P.row]
  have he (r t) : E r ∩ E t = (C r ∩ C t).image p := by
    symm
    apply image_inter_of_injOn
    exact hp.mono (Set.union_subset (sub r) (sub t))
  have lin (r t) (hn : r ≠ t) : (E r ∩ E t).card ≤ 1 := by
    rw [he]
    apply card_image_le.trans
    refine (card_le_card ?_).trans (P.lin r t hn)
    exact inter_subset_inter inter_subset_left inter_subset_left
  have inj : Set.InjOn E (↑L : Set Row) := by
    intro r hr t _ e
    by_contra hn
    have := lin r t hn
    rw [← e,inter_self,ce r hr] at this
    split at this <;> omega
  have ss : S ⊆ L := sdiff_subset
  have sb : B ⊆ L := inter_subset_left
  have same (r) (hr : r ∈ L) (t) (ht : t ∉ L) (i j) (hi : i ∈ C r) (hj : j ∈ C r)
      (hti : i ∈ P.R t) (htj : j ∈ P.R t) : i = j := by
    exact card_le_one.mp (P.lin r t (by rintro rfl; contradiction)) _
      (mem_inter.mpr ⟨(mem_inter.mp hi).1,hti⟩) _ (mem_inter.mpr ⟨(mem_inter.mp hj).1,htj⟩)
  have ofx (k) : f k ∉ L := fun h' => (out _ h').1 (fx _)
  have ofy (k) : g k ∉ L := fun h' => (out _ h').2.1 (gy _)
  refine ⟨⟨M,v a,S.image E,B.image E,?_,mr,mc,twice,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · split at cm <;> tauto
  · rw [card_image_of_injOn (inj.mono ss)]
    split at cs <;> omega
  · rw [card_image_of_injOn (inj.mono ss)]
    split at cs
    · exact fun _ => cs
    · next h' => rw [ite_eq_right h'] at cm; omega
  · rw [card_image_of_injOn (inj.mono ss),card_image_of_injOn (inj.mono sb)]
    split at cs <;> tauto
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    rw [ce _ (ss hr),ite_eq_right (mem_sdiff.mp hr).2]
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    have ha := (mem_inter.mp hr).2
    refine ⟨by rw [ce _ (sb hr),ite_eq_left ha],?_⟩
    intro k hk
    obtain ⟨i,hi,e⟩ := mem_image.mp hk
    obtain ⟨hn,hU⟩ := mem_inter.mp hi
    have hab : a ≠ b := fun eq => (out r (sb hr)).2.2 (eq ▸ ha)
    exact ((mem i).mp hU).2.1 (card_le_one.mp (P.lin r (g (v a))
      (fun eq => ofy _ (eq ▸ sb hr))) _ (mem_inter.mpr ⟨hn,by rw [← (Prod.mk.inj e).2]; exact hv _ hU⟩)
      _ (mem_inter.mpr ⟨(P.inc _ _).mpr ha,(P.inc _ _).mpr (gv _ ya.symm xa.symm hab)⟩))
  · intro s hs
    rw [← image_union] at hs
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    have hr' := union_subset ss sb hr
    refine ⟨disjoint_left.mpr ?_,?_,?_⟩
    · intro z hz hz'
      exact (mem_sdiff.mp hz').2 (image_subset_image (sub _) hz)
    · intro c hc d hd e
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      change u i = u j at e
      exact congrArg p (same r hr' _ (ofx (u i)) _ _ hi hj (hu _ (sub _ hi)) (by rw [e]; exact hu _ (sub _ hj)))
    · intro c hc d hd e
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      change v i = v j at e
      exact congrArg p (same r hr' _ (ofy (v i)) _ _ hi hj (hv _ (sub _ hi)) (by rw [e]; exact hv _ (sub _ hj)))
  · intro s hs t ht hne
    rw [← image_union] at hs ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact lin i j (mt (congrArg E) hne)
  · intro s hs t ht hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    rw [disjoint_iff_inter_eq_empty,he]
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨k,hk,_⟩ := mem_image.mp hz
    obtain ⟨ki,kj⟩ := mem_inter.mp hk
    exact ((mem k).mp (sub _ ki)).2.1 (card_le_one.mp (P.lin i j (mt (congrArg E) hne)) _
      (mem_inter.mpr ⟨(mem_inter.mp ki).1,(mem_inter.mp kj).1⟩) _ (mem_inter.mpr
      ⟨(P.inc _ _).mpr (mem_inter.mp hi).2,(P.inc _ _).mpr (mem_inter.mp hj).2⟩))
#print axioms dualOf
end P33
