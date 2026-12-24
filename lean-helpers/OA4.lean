import Proto4
open Finset
namespace Rook
namespace Proto4
variable {P : Base4} (Q : Proto4 P)
private lemma same {i t s : Fin 3} {x : Y} (h : x ∈ Q.part i t) (k : x ∈ Q.part i s) : t = s := by
  have ne : Q.a i ≠ x := fun e => disjoint_left.mp P.ah (Q.am i) (e.symm ▸ Q.dm x (Q.ps _ _ h))
  have eq := P.uniq (Q.rowA i t) (Q.rowA i s) (mem_insert_self ..) (mem_insert_self ..)
    (mem_insert_of_mem (mem_insert_of_mem h)) (mem_insert_of_mem (mem_insert_of_mem k)) ne
  have hu : Q.u i t ∈ insert (Q.a i) (insert (Q.u i s) (Q.part i s)) := by
    rw [← eq]; simp
  rcases mem_insert.mp hu with e|hu
  · exact False.elim (disjoint_left.mp P.ah (Q.am i) (e ▸ Q.um i t))
  rcases mem_insert.mp hu with e|hu
  · exact (Q.ui e).2
  exact False.elim (Q.ud _ _ (Q.ps _ _ hu))

private lemma coverage (i : Fin 3) : (univ.biUnion (Q.part i)) = Q.d := by
  apply eq_of_subset_of_card_le
  · exact biUnion_subset.mpr (fun t _ => Q.ps i t)
  have pw : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (Q.part i) := by
    intro t _ s _ ne
    exact disjoint_left.mpr fun _ ht hs => ne (Q.same ht hs)
  rw [card_biUnion pw]; simp [Q.pc,Q.dc]

private lemma labels : ∃ l : Fin 3 → Q.d → Fin 3, (∀ i x, x.val ∈ Q.part i (l i x)) ∧
    (∀ i j, i ≠ j → Function.Bijective (fun x => (l i x, l j x))) := by
  have h : ∀ i (x : Q.d), ∃ t, x.val ∈ Q.part i t := by
    intro i x
    have : x.val ∈ univ.biUnion (Q.part i) := by simpa only [Q.coverage i] using x.property
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp this
    exact ⟨t,ht⟩
  choose l m using h
  refine ⟨l, m, ?_⟩
  intro i j ne
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_,by simp [Q.dc]⟩
  intro x y he
  obtain ⟨hi,hj⟩ := Prod.mk.inj he
  have hyi := m i y
  have hyj := m j y
  rw [← hi] at hyi
  rw [← hj] at hyj
  apply Subtype.ext
  by_contra n
  have eq := P.uniq (Q.rowA i (l i x)) (Q.rowA j (l j x))
    (mem_insert_of_mem (mem_insert_of_mem (m i x))) (mem_insert_of_mem (mem_insert_of_mem (m j x)))
    (mem_insert_of_mem (mem_insert_of_mem hyi)) (mem_insert_of_mem (mem_insert_of_mem hyj)) n
  have ha : Q.a j ∈ insert (Q.a i) (insert (Q.u i (l i x)) (Q.part i (l i x))) := by rw [eq]; simp
  exact ne (Q.ai (P.aa (Q.rowA _ _) (mem_insert_self ..) ha (Q.am _) (Q.am _)))

/-- Normalize the order-three Latin square by relabeling second and third symbols. -/
private lemma lat (L : Fin 3 → Fin 3 → Fin 3) (r : ∀ t, Function.Injective (L t))
    (c : ∀ s, Function.Injective (fun t => L t s)) :
    ∃ p : Equiv.Perm (Fin 3), ∀ t s, L t (p s) = L (t+s) 0 := by
  let e := Equiv.ofBijective _ (r 0).bijective_of_finite
  let f := Equiv.ofBijective _ (c 0).bijective_of_finite
  let p := f.trans e.symm
  have p0 : p 0 = 0 := e.symm_apply_apply 0
  have p1 (s) : L 0 (p s) = L s 0 := e.apply_symm_apply (f s)
  have neq (t s v : Fin 3) (hv : L t (p s) = L v 0) :
      (v = s ↔ t = 0) ∧ (v = t ↔ s = 0) := by
    constructor
    · rw [← (c 0).eq_iff,← hv,← p1, (c _).eq_iff]
    · rw [← (c 0).eq_iff,← hv,(r t).eq_iff, ← p0,p.injective.eq_iff,p0]
  have off (t s : Fin 3) (h : t ≠ s) : L t (p s) = L (t+s) 0 := by
    obtain ⟨v,hv⟩ := (c 0).bijective_of_finite.2 (L t (p s))
    have hv' : L t (p s) = L v 0 := hv.symm
    have small : ∀ a b z : Fin 3, a ≠ b → ((z=b ↔ a=0) ∧ (z=a ↔ b=0)) → z=a+b := by decide
    rw [hv',small t s v h (neq t s v hv')]
  refine ⟨p,fun t s => ?_⟩
  by_cases h : t = s
  · subst s
    obtain ⟨v,hv⟩ := (c 0).bijective_of_finite.2 (L t (p t))
    have hv' : L t (p t) = L v 0 := hv.symm
    have excl : ∀ s, t ≠ s → v ≠ t+s := by
      intro s h ne
      exact h (p.injective (r t (by rw [hv',ne,off t s h])))
    have small : ∀ a z : Fin 3, (∀ b, a ≠ b → z ≠ a+b) → z=a+a := by decide
    rw [hv', small _ _ excl]
  exact off t s h

private lemma normalize : ∃ (q : Fin 3 → Fin 3 → Fin 3) (d : Fin 3 → Fin 3 → Y),
    (∀ i, Function.Injective (q i)) ∧ (∀ i j, d i j ∈ Q.d) ∧
    (∀ i j k l, d i j = d k l → i=k ∧ j=l) ∧
    (∀ i t, Q.part i (q i t) = {d 0 t, d 1 (t-i), d 2 (t-2*i)}) := by
  obtain ⟨l, hl, bij⟩ := Q.labels
  let e := Equiv.ofBijective _ (bij 0 1 (by decide))
  let z (t s) := e.symm (t,s)
  have l0 (t s) : l 0 (z t s) = t := congrArg Prod.fst (e.apply_symm_apply (t,s))
  have l1 (t s) : l 1 (z t s) = s := congrArg Prod.snd (e.apply_symm_apply (t,s))
  let L (t s) := l 2 (z t s)
  have r (t) : Function.Injective (L t) := by
    intro a b h
    have eq : z t a = z t b := (bij 0 2 (by decide)).1 (Prod.ext ((l0 _ _).trans (l0 _ _).symm) h)
    rw [← l1 t a,eq,l1]
  have c (s) : Function.Injective (fun t => L t s) := by
    intro a b h
    have eq : z a s = z b s := (bij 1 2 (by decide)).1 (Prod.ext ((l1 _ _).trans (l1 _ _).symm) h)
    rw [← l0 a s,eq,l0]
  obtain ⟨p, hp⟩ := lat L r c
  let q (i t : Fin 3) := if i = 0 then t else if i = 1 then p t else L (-t) 0
  let d (i j : Fin 3) := z j (p (j+i))
  have qi (i) : Function.Injective (q i) := by
    by_cases h : i = 0
    · intro a b he; simpa [q,h] using he
    by_cases g : i = 1
    · simpa [q,h,g] using p.injective
    intro a b he
    simp only [q, ite_eq_right h, ite_eq_right g] at he
    exact neg_injective ((c 0) he)
  have di (i j k m) (h : (d i j).val = (d k m).val) : i=k ∧ j=m := by
    have eq : d i j = d k m := Subtype.ext h
    have h0 : j = m := (l0 _ _).symm.trans ((congrArg (l 0) eq).trans (l0 _ _))
    subst m
    exact ⟨add_left_cancel (p.injective ((l1 _ _).symm.trans ((congrArg (l 1) eq).trans (l1 _ _)))),rfl⟩
  have pos (i x y) : l i (d x y) = q i (y+x*i) := by
    fin_cases i
    · simp [q,d,l0]
    · simp [q,d,l1]
    · change L y (p (y+x)) = L (-(y+x*2)) 0
      rw [hp,show y+(y+x) = -(y+x*2) from (by decide : ∀ a b : Fin 3, a+(a+b) = -(a+b*2)) y x]
  have part (i t x) : (d x (t-x*i)).val ∈ Q.part i (q i t) := by
    have h := hl i (d x (t-x*i))
    rwa [pos,sub_add_cancel] at h
  refine ⟨q,fun i j => (d i j).val,qi,fun _ _ => Subtype.property _,di,?_⟩
  intro i t
  symm
  apply eq_of_subset_of_card_le
  · simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨by simpa using part i t 0,by simpa using part i t 1,part i t 2⟩
  have ne (a b j k : Fin 3) (h : a ≠ b) : (d a j).val ≠ (d b k).val := fun e => h (di _ _ _ _ e).1
  simp [Q.pc,card_insert_of_notMem,ne 0 1 _ _ (by decide),ne 0 2 _ _ (by decide),ne 1 2 _ _ (by decide)]

private lemma perm_image (u q : Fin 3 → Y) (p : Fin 3 → Fin 3) (h : Function.Injective p)
    (hu : ∀ i, q i = u (p i)) : ({q 0,q 1,q 2} : Word) = {u 0,u 1,u 2} := by
  have E (f : Fin 3 → Y) : ({f 0,f 1,f 2} : Word) = univ.image f := by
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]; simp
  rw [E,E,show q = u ∘ p from funext hu, ← Finset.image_image]
  congr 1
  exact eq_of_subset_of_card_le (subset_univ _) (by rw [card_image_of_injective _ h])
end Proto4

theorem frame4 (P : Base4) (Q : Proto4 P) : Nonempty (Frame4 P) := by
  obtain ⟨q,d,qi,dm,di,hh⟩ := Q.normalize
  refine ⟨⟨Q.a,fun i j => Q.u i (q i j),d,Q.am,fun _ _ => Q.um _ _,
    fun i j => Q.dm _ (dm i j),Q.ai,?_,di _ _ _ _,?_,?_,?_⟩⟩
  · intro i j k l he
    obtain ⟨rfl,h⟩ := Q.ui he
    exact ⟨rfl, qi _ h⟩
  · intro i j k l he
    exact Q.ud _ _ (he.symm ▸ dm k l)
  · intro i
    rw [Proto4.perm_image (Q.u i) (fun j => Q.u i (q i j)) _ (qi i) (fun _ => rfl)]
    exact Q.rowB i
  · intro i t
    simpa only [hh] using Q.rowA i (q i t)
end Rook
#print axioms Rook.frame4
