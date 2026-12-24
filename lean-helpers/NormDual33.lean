import Rename33
open Finset
namespace P33
private theorem labels (a b d : F) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ r : Equiv.Perm F, r a = 0 ∧ r b = 1 ∧ r d = 2 := by
  let u := Equiv.swap a (0:F)
  have ua : u a = 0 := Equiv.swap_apply_left _ _
  have ub : u b ≠ 0 := ua ▸ u.injective.ne hab.symm
  let v := u.trans (Equiv.swap (u b) 1)
  have va : v a = 0 := by
    change Equiv.swap _ _ (u a) = 0
    rw [ua,Equiv.swap_apply_of_ne_of_ne ub.symm (by decide)]
  have vb : v b = 1 := Equiv.swap_apply_left _ _
  have vd : v d ≠ 0 := va ▸ v.injective.ne had.symm
  have vd' : v d ≠ 1 := vb ▸ v.injective.ne hbd.symm
  refine ⟨v.trans (Equiv.swap (v d) 2), ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change Equiv.swap _ _ (v a) = 0
    rw [va,Equiv.swap_apply_of_ne_of_ne vd.symm (by decide)]
  · change Equiv.swap _ _ (v b) = 1
    rw [vb,Equiv.swap_apply_of_ne_of_ne vd'.symm (by decide)]

private theorem normBy (D : Dual) (k : ℕ) (r c : Equiv.Perm F)
    (h : ∀ x y, (x,y) ∈ D.miss ↔ forbidden k (r x) (c y))
    (hj : k = 0 ∧ 14 ≤ D.S.card ∨ k = 1 ∧ c D.j = 1 ∨ k = 2 ∧ c D.j = 2) :
    ∃ k D', Normal k D' := by
  refine ⟨k, D.rename r c, ?_, ?_⟩
  · intro x y
    change (x,y) ∈ D.miss.map (cellPerm r c).toEmbedding ↔ _
    rw [mem_map_equiv]
    change (r.symm x,c.symm y) ∈ D.miss ↔ _
    rw [h, r.apply_symm_apply, c.apply_symm_apply]
  · simpa only [Dual.rename, card_map] using hj

private def graphF (f : F → F) : Finset Cell :=
  univ.map ⟨fun i => (i,f i), fun _ _ e => congrArg Prod.fst e⟩

private theorem graphCard (f : F → F) : (graphF f).card = 6 := by
  simp [graphF, F]

private theorem graphMem (f : F → F) (x y : F) : (x,y) ∈ graphF f ↔ f x = y := by
  rw [graphF, mem_map]
  change (∃ i ∈ univ, (i,f i) = (x,y)) ↔ _
  simp

private theorem graphSub (D : Dual) (f : F → F) (hf : ∀ i, (i, f i) ∈ D.miss) :
    graphF f ⊆ D.miss := by
  rintro ⟨i,j⟩ he
  obtain rfl := (graphMem f i j).mp he
  exact hf i

private theorem normSix (D : Dual) (h6 : D.miss.card = 6) : ∃ k D', Normal k D' := by
  choose f hf using D.rows
  have eq : graphF f = D.miss := eq_of_subset_of_card_le (graphSub D f hf) (by rw [h6,graphCard])
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := D.cols j
    rw [←eq,graphMem] at hi
    exact ⟨i,hi⟩
  let r := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,rfl⟩)
  apply normBy D 0 r (Equiv.refl _) _ (Or.inl ⟨rfl,D.six h6⟩)
  intro x y
  rw [←eq,graphMem]
  exact Iff.rfl

private theorem doubleRow (D : Dual) (h7 : D.miss.card = 7) :
    ∃ x d c : F, d ≠ c ∧ d ≠ D.j ∧ (x,d) ∈ D.miss ∧ (x,c) ∈ D.miss := by
  have hlt : (univ : Finset F).card < D.miss.card := by rw [h7]; decide
  obtain ⟨⟨x,d⟩,hd,⟨x',c⟩,hc,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := Prod.fst) (fun _ _ => mem_univ _)
  change x = x' at he
  subst x'
  have hdc : d ≠ c := fun e => hn (by rw [e])
  by_cases hj : d = D.j
  · exact ⟨x,c,d,hdc.symm, hj ▸ hdc.symm,hc,hd⟩
  · exact ⟨x,d,c,hdc,hj,hd,hc⟩

private theorem extraEdge (D : Dual) (h7 : D.miss.card = 7) :
    ∃ x c : F, ∃ f : F → F, f x ≠ c ∧ f x ≠ D.j ∧
      ∀ i y, (i,y) ∈ D.miss ↔ f i = y ∨ (i = x ∧ y = c) := by
  obtain ⟨x,d,c,hdc,hdj,hd,hc⟩ := doubleRow D h7
  choose g hg using D.rows
  let f : F → F := fun i => if i = x then d else g i
  have fx : f x = d := by simp [f]
  have hf : ∀ i, (i, f i) ∈ D.miss := by
    intro i
    by_cases hi : i = x
    · rw [hi,fx]; exact hd
    · simpa [f,hi] using hg i
  have hn : (x,c) ∉ graphF f := by rw [graphMem,fx]; exact hdc
  have eq : insert (x,c) (graphF f) = D.miss := eq_of_subset_of_card_le
    (insert_subset hc (graphSub D f hf)) (by rw [h7,card_insert_of_notMem hn,graphCard])
  refine ⟨x,c,f,fx ▸ hdc,fx ▸ hdj,?_⟩
  intro i y
  rw [←eq,mem_insert,Prod.mk.injEq,graphMem,or_comm]

private theorem normOne (D : Dual) (x : F) (f : F → F) (hn : f x ≠ D.j)
    (hm : ∀ i y, (i,y) ∈ D.miss ↔ f i = y ∨ (i = x ∧ y = D.j))
    (h7 : D.miss.card = 7) : ∃ k D', Normal k D' := by
  have hs : Function.Surjective f := by
    intro y
    by_cases he : y = D.j
    · subst y
      obtain ⟨z,w,hzw,hz,hw⟩ := D.twice h7
      rw [hm] at hz hw
      by_cases hz' : f z = D.j
      · exact ⟨z,hz'⟩
      · exact ⟨w, hw.resolve_right (fun e => hzw ((hz.resolve_left hz').1.trans e.1.symm))⟩
    · obtain ⟨i,hi⟩ := D.cols y
      exact ⟨i,((hm i y).mp hi).resolve_right (fun h => he h.2)⟩
  let p : Equiv.Perm F := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,rfl⟩)
  obtain ⟨d,hd,hd'⟩ : ∃ d : F, p x ≠ d ∧ D.j ≠ d := by
    exact (by decide : ∀ a b : F, ∃ d : F, a ≠ d ∧ b ≠ d) (p x) D.j
  obtain ⟨c,hc,hj,-⟩ := labels (p x) D.j d hn hd hd'
  let r := p.trans c
  have hx : r x = 0 := hc
  apply normBy D 1 r c _ (Or.inr (Or.inl ⟨rfl,hj⟩))
  intro i y
  rw [hm]
  change p i = y ∨ (i = x ∧ y = D.j) ↔ r i = c y ∨ (r i = 0 ∧ c y = 1)
  have e : r i = c y ↔ p i = y := c.injective.eq_iff
  rw [e,←hx,←hj,r.injective.eq_iff,c.injective.eq_iff]

private theorem star (a b : F) :
    forbidden 2 a (Equiv.swap (1:F) 2 b) ↔
      (if a = 0 then 1 else a) = b ∨ (a = 2 ∧ b = 0) := by
  unfold forbidden
  decide +revert

private theorem normTwo (D : Dual) (x a : F) (f : F → F) (hn : f x ≠ D.j)
    (ha : a ≠ D.j) (hm : ∀ i y, (i,y) ∈ D.miss ↔ f i = y ∨ (i = x ∧ y = a))
    (h7 : D.miss.card = 7) : ∃ k D', Normal k D' := by
  obtain ⟨z,w,hzw,hz,hw⟩ := D.twice h7
  have ez := ((hm z _).mp hz).resolve_right (fun h => ha h.2.symm)
  have ew := ((hm w _).mp hw).resolve_right (fun h => ha h.2.symm)
  have hzx : z ≠ x := fun e => hn (e ▸ ez)
  have hwx : w ≠ x := fun e => hn (e ▸ ew)
  let g : F → F := fun i => if i = z then a else f i
  have hs : Function.Surjective g := by
    intro y
    by_cases hy : y = a
    · exact ⟨z,by simp [g,hy]⟩
    by_cases hj : y = D.j
    · exact ⟨w,by simp [g,hzw.symm,ew,hj]⟩
    obtain ⟨i,hi⟩ := D.cols y
    have e := ((hm i y).mp hi).resolve_right (fun h => hy h.2)
    have hi' : i ≠ z := by rintro rfl; exact hj (e.symm.trans ez)
    exact ⟨i,by simp [g,hi',e]⟩
  let p : Equiv.Perm F := Equiv.ofBijective g
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,rfl⟩)
  obtain ⟨r,rz,rw',rx⟩ := labels z w x hzw hzx hwx
  let q := p.symm.trans r
  have qg (i) : q (g i) = r i := r.injective.eq_iff.mpr (p.symm_apply_apply i)
  have qa : q a = 0 := by simpa [g,rz] using qg z
  have qj : q D.j = 1 := by simpa [g,hzw.symm,ew,rw'] using qg w
  have qf (i) : q (f i) = if r i = 0 then 1 else r i := by
    simp only [←rz,r.injective.eq_iff]
    by_cases h : i = z
    · simp [h,ez,qj]
    · simpa [g,h] using qg i
  let c := q.trans (Equiv.swap 1 2)
  have cj : c D.j = 2 := by
    change Equiv.swap 1 2 (q D.j) = 2
    rw [qj,Equiv.swap_apply_left]
  apply normBy D 2 r c _ (Or.inr (Or.inr ⟨rfl,cj⟩))
  intro i y
  change _ ↔ forbidden 2 (r i) (Equiv.swap 1 2 (q y))
  rw [hm,star (r i) (q y),←qf,←rx,←qa,r.injective.eq_iff,q.injective.eq_iff,q.injective.eq_iff]

theorem normDual (D : Dual) : ∃ k D', Normal k D' := by
  rcases D.count with h6 | h7
  · exact normSix D h6
  obtain ⟨x,a,f,_,hn,hm⟩ := extraEdge D h7
  by_cases ha : a = D.j
  · subst a; exact normOne D x f hn hm h7
  exact normTwo D x a f hn ha hm h7

end P33
#print axioms P33.normDual
