import Pair31
namespace Cap31.State
open ExtendPlane Finset
variable (P : State)

private lemma meetUnique {A B : Line} (ha : A ∈ P.C) (hb : B ∈ P.C)
    {p q : Pt} (hp : p ∈ A) (hp' : p ∈ B) (hq : q ∈ A) (hq' : q ∈ B) (hn : p ≠ q) : A = B := by
  by_contra ne
  exact hn (card_le_one.mp (P.pack.p _ ha _ hb ne) _ (mem_inter.mpr ⟨hp,hp'⟩) _ (mem_inter.mpr ⟨hq,hq'⟩))

private lemma outX {A : Line} (ha : A ∈ P.C) {p q : Pt} (hp : p ∈ A) (hq : q ∈ A)
    (hx : q ∈ extra P.C p) : q = p := by
  rcases (mem_filter.mp hx).2 with r|r
  · exact r
  · exact False.elim ((pair_iff p q |>.mp r) _ ha hp hq)

private lemma avoid {G B : Line} (_hb : B ∈ P.C) (hd : Disjoint B G)
    {u v a b : Pt} (hu : u ∈ G) (hv : v ∈ G) (hu' : u ∈ P.H) (hv' : v ∈ P.H)
    (ha : a ∈ B) (hb' : b ∈ B)
    (ea : extra P.C u = insert a (insert P.o G)) (eb : extra P.C v = insert b (insert P.o G))
    {A D : Line} (hA : A ∈ P.C) (hD : D ∈ P.C) (ua : u ∈ A) (ba : b ∈ A)
    (vd : v ∈ D) (ad : a ∈ D) {z : Pt} (za : z ∈ A) (zd : z ∈ D) : False := by
  have ub : u ≠ b := by rintro rfl; exact disjoint_left.mp hd hb' hu
  have av : a ≠ v := by rintro rfl; exact disjoint_left.mp hd ha hv
  have l : 1 < #(A ∩ extra P.C v) := one_lt_card.mpr ⟨u,mem_inter.mpr ⟨ua,by simp [eb,hu]⟩,
    b,mem_inter.mpr ⟨ba,by simp [eb]⟩,ub⟩
  have h := lost_eq P.pack ((P.hd _).mp hv') hA
  obtain ⟨E,he,hdj⟩ : ∃ E ∈ link P.C v, #(E ∩ A) = 0 := by
    by_contra! no
    have : lost P.C v A = 0 := sum_eq_zero fun E he => ite_eq_right (no _ he)
    omega
  obtain ⟨he',ve⟩ := mem_filter.mp he
  have lt : 0 < lost P.C u E := by
    apply sum_pos' (fun _ _ => by split <;> norm_num)
    exact ⟨A,mem_filter.mpr ⟨hA,ua⟩,by rw [inter_comm,hdj]; norm_num⟩
  have ae : a ∈ E := by
    by_contra no
    have sub : E ∩ extra P.C u ⊆ {v} := by
      intro x hx
      obtain ⟨xe,xx⟩ := mem_inter.mp hx
      rw [ea,mem_insert,mem_insert] at xx
      rcases xx with rfl|rfl|xg
      · contradiction
      · exact False.elim (P.ho _ he' xe)
      · exact mem_singleton.mpr (P.outX he' ve xe (by simp [eb,xg]))
    have t := card_le_card sub
    rw [card_singleton] at t
    have := lost_eq P.pack ((P.hd _).mp hu') he'
    omega
  have eq := P.meetUnique he' hD ae ad ve vd av
  subst E
  exact (card_pos.mpr ⟨z,mem_inter.mpr ⟨zd,za⟩⟩).ne' hdj

private lemma four {G B : Line} (hb : B ∈ P.C) (hd : Disjoint B G) (hs : #G = 5)
    (h3 : #(B ∩ P.H) ≤ 3) {U : Line} (hx : ∀ j ∈ G, ∃ x ∈ U, extra P.C j = insert x (insert P.o G)) : 4 ≤ #U := by
  have sub : B ⊆ (B ∩ P.H) ∪ U := by
    intro y hy
    by_cases hu : y ∈ U
    · exact mem_union_right _ hu
    have nh : y ∉ G := disjoint_left.mp hd hy
    have he : G ∩ extra P.C y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨jg,jx⟩ := mem_inter.mp hj
      obtain ⟨x,xu,e⟩ := hx j jg
      rw [← ExtendPlane.symm, e,mem_insert,mem_insert] at jx
      rcases jx with rfl|rfl|h
      · contradiction
      · exact P.ho _ hb hy
      · contradiction
    have l := cover_sum P.pack y G
    rw [he,card_empty,hs,ite_eq_right nh] at l
    have sum : ∑ A ∈ link P.C y, (#(G ∩ A) : ℤ) ≤ ∑ A ∈ link P.C y, (if A = B then (0:ℤ) else 1) := by
      apply sum_le_sum
      intro A ha
      split
      · subst A; rw [inter_comm,disjoint_iff_inter_eq_empty.mp hd,card_empty]; norm_num
      · suffices #(G ∩ A) ≤ 1 by exact_mod_cast this
        apply card_le_one.mpr
        intro u hu v hv
        obtain ⟨x,_,e⟩ := hx v (mem_inter.mp hv).1
        exact P.outX (mem_filter.mp ha).1 (mem_inter.mp hv).2 (mem_inter.mp hu).2
          (by simp [e,(mem_inter.mp hu).1])
    have bl : B ∈ link P.C y := mem_filter.mpr ⟨hb,hy⟩
    rw [← sum_erase_add _ (fun A => if A = B then (0:ℤ) else 1) bl, ite_eq_left rfl,add_zero] at sum
    have h : ∑ A ∈ (link P.C y).erase B, (if A = B then (0:ℤ) else 1) =
        (#(link P.C y) : ℤ) - 1 := by
      rw [sum_congr rfl (g:=fun _ => (1:ℤ)) (fun A ha => ite_eq_right (mem_erase.mp ha).1),sum_const,nsmul_eq_mul,card_erase_of_mem bl]
      have := card_pos.mpr ⟨_,bl⟩; omega
    rw [h] at sum
    have g := P.ge y
    change 1 ≤ 7 - (#(link P.C y) : ℤ) at g
    exact mem_union_left _ (mem_inter.mpr ⟨hy,(P.hd _).mpr (show 7 - (#(link P.C y) : ℤ) = 1 by omega)⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [P.pack.w _ hb] at this; omega

private lemma passing {u z : Pt} (hz : z ∉ extra P.C u) : ∃ A ∈ P.C, u ∈ A ∧ z ∈ A := by
  simp only [extra,mem_filter,mem_univ,true_and,pair_iff] at hz
  push Not at hz
  exact hz.2

theorem tuples {i} (_hi : i ∈ P.H) (hs : #(P.grp i) = 5) {B : Line} (hb : B ∈ P.C)
    (hdis : Disjoint B (P.grp i)) (h3 : #(B ∩ P.H) ≤ 3)
    (hx : ∀ j ∈ P.grp i, ∃ x ∈ B, extra P.C j = insert x (insert P.o (P.grp i))) :
    ∃ (x : Fin 5 → Fin 7), 4 ≤ #(univ.image x) ∧ ∃ f : Fin 30 → Fin 5 → Fin 7,
    (∀ z, Function.Injective (f z)) ∧ (∀ z i, f z i ≠ x i) ∧
    (∀ z i j, f z i = x j → f z j ≠ x i) ∧
    (∀ z w i j, z ≠ w → f z i = f w i → f z j = f w j → i = j) := by
  let G := P.grp i
  let e := (equivFinOfCardEq hs).symm
  let b := (equivFinOfCardEq (P.pack.w _ hb)).symm
  let Z := (insert P.o (B ∪ G))ᶜ
  have hz : #Z = 30 := by
    have no : P.o ∉ B ∪ G := fun h => (mem_union.mp h).elim (P.ho _ hb) (fun h => P.onH (mem_inter.mp h).2)
    rw [show Z = _ from rfl,card_compl,hn,card_insert_of_notMem no,card_union_of_disjoint hdis,P.pack.w _ hb,hs]
  let z := (equivFinOfCardEq hz).symm
  have ext (t) : (z t).val ∉ B := fun h => mem_compl.mp (z t).property (mem_insert_of_mem (mem_union_left _ h))
  have eg (j) := (e j).property
  have eh (j) : (e j).val ∈ P.H := (mem_inter.mp (eg j)).2
  have eb (j k) : (e j).val ≠ (b k).val := fun h => disjoint_left.mp hdis (b k).property (h ▸ eg j)
  have ex (j) : ∃ k, extra P.C (e j).val = insert (b k).val (insert P.o G) := by
    obtain ⟨x,m,q⟩ := hx _ (eg j)
    exact ⟨b.symm ⟨x,m⟩,by rw [b.apply_symm_apply]; exact q⟩
  choose x xe using ex
  refine ⟨x,?_,?_⟩
  · apply le_trans _ (card_image_le (s:=univ.image x) (f:=fun k => (b k).val))
    apply P.four hb hdis hs h3
    intro v hv
    obtain ⟨j,hj⟩ := e.surjective ⟨v,hv⟩
    exact ⟨_,mem_image_of_mem _ (mem_image_of_mem x (mem_univ j)),by simpa [hj] using xe j⟩
  have existsA (t j) : ∃ A ∈ P.C, (e j).val ∈ A ∧ (z t).val ∈ A := by
    apply P.passing
    rw [xe, mem_insert,mem_insert]
    rintro (q|q|q)
    · exact ext t (by rw [q]; exact (b _).property)
    · exact mem_compl.mp (z t).property (mem_insert.mpr (.inl q))
    · exact mem_compl.mp (z t).property (mem_insert_of_mem (mem_union_right _ q))
  choose A Ac Ae Az using existsA
  have only (t j k) (m : (e k).val ∈ A t j) : j = k := by
    symm
    exact e.injective (Subtype.ext (P.outX (Ac t j) (Ae t j) m (by rw [xe]; simp [G,eg])))
  have existsF (t j) : ∃ k, (b k).val ∈ A t j := by
    by_contra! no
    have h := lost_eq P.pack ((P.hd _).mp (eh j)) hb
    have sub : B ∩ extra P.C (e j).val ⊆ {(b (x j)).val} := by
      intro v hv
      obtain ⟨vb,vx⟩ := mem_inter.mp hv
      rw [xe,mem_insert,mem_insert] at vx
      rcases vx with rfl|rfl|vg
      · simp
      · exact False.elim (P.ho _ hb vb)
      · exact False.elim (disjoint_left.mp hdis vb vg)
    have d : A t j ∩ B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨k,hk⟩ := b.surjective ⟨v,(mem_inter.mp hv).2⟩
      exact no k (by rw [hk]; exact (mem_inter.mp hv).1)
    have lt : 0 < lost P.C (e j).val B := by
      apply sum_pos' (fun _ _ => by split <;> norm_num)
      exact ⟨_, mem_filter.mpr ⟨Ac t j,Ae t j⟩,by simp [d]⟩
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  choose f fm using existsF
  have same (t w j) (h : f t j = f w j) : (z w).val ∈ A t j := by
    have m := fm t j
    rw [h] at m
    rw [P.meetUnique (Ac t j) (Ac w j) (Ae t j) (Ae w j) m (fm w j) (eb _ _)]
    exact Az w j
  refine ⟨f,?_,?_,?_,?_⟩
  · intro t j k h
    have m := fm t j
    rw [h] at m
    apply only t j k
    rw [P.meetUnique (Ac t j) (Ac t k) (Az t j) (Az t k) m (fm t k)
      (fun q => ext t (by rw [q]; exact (b _).property))]
    exact Ae t k
  · intro t j h
    have m := fm t j
    rw [h] at m
    exact eb j _ (P.outX (Ac t j) (Ae t j) m (by rw [xe]; simp)).symm
  · intro t j k h h'
    have m := fm t j
    have n := fm t k
    rw [h] at m
    rw [h'] at n
    exact P.avoid hb hdis (eg j) (eg k) (eh j) (eh k) (b _).property (b _).property (xe j) (xe k)
      (Ac t j) (Ac t k) (Ae t j) m (Ae t k) n (Az t j) (Az t k)
  · intro t w j k ne h h'
    apply only t j k
    rw [P.meetUnique (Ac t j) (Ac t k) (Az t j) (Az t k) (same t w j h) (same t w k h')
      (fun q => ne (z.injective (Subtype.ext q)))]
    exact Ae t k
#print axioms tuples
end Cap31.State
