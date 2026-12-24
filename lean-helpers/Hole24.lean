import Rook24
namespace Rook
open Finset
def holes24 (k : Fin 3) (i j : R) : Prop :=
  if k = 0 then i = j else if k = 1 then
    (i = 0 ∧ j ≤ 1) ∨ (j = 0 ∧ i ≤ 1) ∨ (i = j ∧ i > 1)
  else (i = 0 ∧ 1 ≤ j ∧ j ≤ 2) ∨ (j = 0 ∧ 1 ≤ i ∧ i ≤ 2) ∨ (i = j ∧ i ≥ 3)
instance (k : Fin 3) (i j : R) : Decidable (holes24 k i j) := by unfold holes24; infer_instance

-- The two-star classification follows the proof for order six (NormDual33).
private structure DH where
  miss : Finset (R × R)
  j : R
  rows : ∀ i, ∃ j, (i,j) ∈ miss
  cols : ∀ j, ∃ i, (i,j) ∈ miss
  twice : miss.card = 6 → ∃ x z, x ≠ z ∧ (x,j) ∈ miss ∧ (z,j) ∈ miss
private def resultH (D : DH) := ∃ (k : Fin 3) (p q : Equiv.Perm R), ∀ i j, (i,j) ∈ D.miss ↔ holes24 k (p i) (q j)
private theorem labels (a b d : R) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ r : Equiv.Perm R, r a = 0 ∧ r b = 1 ∧ r d = 2 := by
  let u := Equiv.swap a (0:R)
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

private def graphF (f : R → R) : Finset (R × R) :=
  univ.map ⟨fun i => (i,f i), fun _ _ e => congrArg Prod.fst e⟩

private theorem graphCard (f : R → R) : (graphF f).card = 5 := by
  simp [graphF, R]

private theorem graphMem (f : R → R) (x y : R) : (x,y) ∈ graphF f ↔ f x = y := by
  rw [graphF, mem_map]
  change (∃ i ∈ univ, (i,f i) = (x,y)) ↔ _
  simp

private theorem graphSub (D : DH) (f : R → R) (hf : ∀ i, (i, f i) ∈ D.miss) :
    graphF f ⊆ D.miss := by
  rintro ⟨i,j⟩ he
  obtain rfl := (graphMem f i j).mp he
  exact hf i

private theorem normSix (D : DH) (h6 : D.miss.card = 5) : resultH D := by
  choose f hf using D.rows
  have eq : graphF f = D.miss := eq_of_subset_of_card_le (graphSub D f hf) (by rw [h6,graphCard])
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := D.cols j
    rw [←eq,graphMem] at hi
    exact ⟨i,hi⟩
  let r := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,rfl⟩)
  refine ⟨0,r,Equiv.refl _,?_⟩
  intro x y
  rw [←eq,graphMem]
  exact Iff.rfl

private theorem doubleRow (D : DH) (h7 : D.miss.card = 6) :
    ∃ x d c : R, d ≠ c ∧ d ≠ D.j ∧ (x,d) ∈ D.miss ∧ (x,c) ∈ D.miss := by
  have hlt : (univ : Finset R).card < D.miss.card := by rw [h7]; decide
  obtain ⟨⟨x,d⟩,hd,⟨x',c⟩,hc,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := Prod.fst) (fun _ _ => mem_univ _)
  change x = x' at he
  subst x'
  have hdc : d ≠ c := fun e => hn (by rw [e])
  by_cases hj : d = D.j
  · exact ⟨x,c,d,hdc.symm, hj ▸ hdc.symm,hc,hd⟩
  · exact ⟨x,d,c,hdc,hj,hd,hc⟩

private theorem extraEdge (D : DH) (h7 : D.miss.card = 6) :
    ∃ x c : R, ∃ f : R → R, f x ≠ c ∧ f x ≠ D.j ∧
      ∀ i y, (i,y) ∈ D.miss ↔ f i = y ∨ (i = x ∧ y = c) := by
  obtain ⟨x,d,c,hdc,hdj,hd,hc⟩ := doubleRow D h7
  choose g hg using D.rows
  let f : R → R := fun i => if i = x then d else g i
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

private theorem normOne (D : DH) (x : R) (f : R → R) (hn : f x ≠ D.j)
    (hm : ∀ i y, (i,y) ∈ D.miss ↔ f i = y ∨ (i = x ∧ y = D.j))
    (h7 : D.miss.card = 6) : resultH D := by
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
  let p : Equiv.Perm R := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,rfl⟩)
  obtain ⟨d,hd,hd'⟩ : ∃ d : R, p x ≠ d ∧ D.j ≠ d := by
    exact (by decide : ∀ a b : R, ∃ d : R, a ≠ d ∧ b ≠ d) (p x) D.j
  obtain ⟨c,hc,hj,-⟩ := labels (p x) D.j d hn hd hd'
  let r := p.trans c
  have hx : r x = 0 := hc
  have h : ∀ a b : R, holes24 1 a (Equiv.swap 0 1 b) ↔ a = b ∨ (a = 0 ∧ b = 1) := by decide
  refine ⟨1,r,c.trans (Equiv.swap 0 1),?_⟩
  intro i y
  rw [hm,Equiv.trans_apply c,h]
  change p i = y ∨ (i = x ∧ y = D.j) ↔ r i = c y ∨ (r i = 0 ∧ c y = 1)
  have e : r i = c y ↔ p i = y := c.injective.eq_iff
  rw [e,←hx,←hj,r.injective.eq_iff,c.injective.eq_iff]

private theorem star (a b : R) :
    holes24 2 (Equiv.swap 0 2 a) (Equiv.swap 0 2 (Equiv.swap (1:R) 2 b)) ↔
      (if a = 0 then 1 else a) = b ∨ (a = 2 ∧ b = 0) := by
  decide +revert

private theorem normTwo (D : DH) (x a : R) (f : R → R) (hn : f x ≠ D.j)
    (ha : a ≠ D.j) (hm : ∀ i y, (i,y) ∈ D.miss ↔ f i = y ∨ (i = x ∧ y = a))
    (h7 : D.miss.card = 6) : resultH D := by
  obtain ⟨z,w,hzw,hz,hw⟩ := D.twice h7
  have ez := ((hm z _).mp hz).resolve_right (fun h => ha h.2.symm)
  have ew := ((hm w _).mp hw).resolve_right (fun h => ha h.2.symm)
  have hzx : z ≠ x := fun e => hn (e ▸ ez)
  have hwx : w ≠ x := fun e => hn (e ▸ ew)
  let g : R → R := fun i => if i = z then a else f i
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
  let p : Equiv.Perm R := Equiv.ofBijective g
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
  refine ⟨2,r.trans (Equiv.swap 0 2), (q.trans (Equiv.swap 1 2)).trans (Equiv.swap 0 2),?_⟩
  intro i y
  simp only [Equiv.trans_apply]
  rw [hm,star (r i) (q y),←qf,←rx,←qa,r.injective.eq_iff,q.injective.eq_iff,q.injective.eq_iff]

theorem hole24 (H : Finset (R × R)) (lo : 5 ≤ #H) (hi : #H ≤ 6) (hr : ∀ i, ∃ j, (i,j) ∈ H) (hc : ∀ j, ∃ i, (i,j) ∈ H) :
    ∃ (k : Fin 3) (p q : Equiv.Perm R), ∀ i j, (i,j) ∈ H ↔ holes24 k (p i) (q j) := by
  by_cases h : #H = 5
  · exact normSix ⟨H,0,hr,hc,fun e => by omega⟩ h
  have h7 : #H = 6 := by omega
  have hlt : (univ : Finset R).card < H.card := by rw [h7]; decide
  obtain ⟨⟨x,j⟩,hx,⟨z,j'⟩,hz,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := Prod.snd) (fun _ _ => mem_univ _)
  change j = j' at he
  subst j'
  let D : DH := ⟨H,j,hr,hc,fun _ => ⟨x,z,fun e => hn (by rw [e]),hx,hz⟩⟩
  obtain ⟨x,a,f,_,hn,hm⟩ := extraEdge D h7
  by_cases ha : a = D.j
  · subst a; exact normOne D x f hn hm h7
  exact normTwo D x a f hn ha hm h7

end Rook
#print axioms Rook.hole24
