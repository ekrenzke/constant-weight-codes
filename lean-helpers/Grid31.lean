import Seven31
open Finset ExtendPlane
namespace Cap31
variable {C : Finset (Finset P43)} {A : Finset P43}

private structure Rays (C : Finset (Finset P43)) (A : Finset P43) (a : P43) where
  B : F6 → Finset P43
  atA : a ∈ A
  full : deg C a = 7
  line : ∀ i, B i ∈ C
  mem : ∀ i, a ∈ B i
  ne : ∀ i, B i ≠ A
  inj : Function.Injective B
  onto : ∀ x ∉ A, ∃ i, x ∈ B i

private lemma makeRays (hc : Pack C) (ha : A ∈ C) {a : P43}
    (h : a ∈ A ∩ ({i : P43 | deg C i = 7} : Finset P43)) : Nonempty (Rays C A a) := by
  obtain ⟨hat,hf⟩ := mem_inter.mp h
  have hd := (mem_filter.mp hf).2
  let D := (link C a).erase A
  have hD : #D = 6 := by
    have he : #(link C a) = 7 := by unfold link; unfold deg at hd; omega
    have hm : A ∈ link C a := mem_filter.mpr ⟨ha, hat⟩
    rw [show D = _ from rfl, card_erase_of_mem hm, he]
  let e : F6 ≃ ↥D := Fintype.equivOfCardEq (by simp [F6, hD])
  have hB (i) := mem_erase.mp (e i).property
  refine ⟨fun i => (e i).val, hat, hd, fun i => (mem_filter.mp (hB i).2).1,
    fun i => (mem_filter.mp (hB i).2).2, fun i => (hB i).1,
    fun _ _ h => e.injective (Subtype.ext h), ?_⟩
  intro x hx
  have hz : deg (link C a) x ≠ 0 := by
    intro h0
    have he : x ∈ extra C a := mem_filter.mpr ⟨mem_univ _, Or.inr h0⟩
    rw [singleton_extra (by simp [P43]) hc (show defect C a = 0 by simp [defect, hd]),
      mem_singleton] at he
    exact hx (he.symm ▸ hat)
  rw [ne_eq, pair_iff] at hz
  push_neg at hz
  obtain ⟨B,hbc,hab,hxb⟩ := hz
  have hb : B ∈ D := mem_erase.mpr ⟨by rintro rfl; contradiction,mem_filter.mpr ⟨hbc,hab⟩⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨B,hb⟩
  exact ⟨i, by rw [hi]; exact hxb⟩

private lemma Rays.inc {a} (r : Rays C A a) (i) :
    r.B i ∈ C ∧ ∃ p ∈ r.B i ∩ A, deg C p = 7 :=
  ⟨r.line i, a, mem_inter.mpr ⟨r.mem i,r.atA⟩,r.full⟩

private lemma Rays.uniq {a} (r : Rays C A a) (hc : Pack C) {x} (hx : x ∉ A)
    {i j} (hi : x ∈ r.B i) (hj : x ∈ r.B j) : i = j := by
  apply r.inj
  by_contra hne
  have eq := card_le_one_iff.mp (hc.p _ (r.line i) _ (r.line j) hne)
    (mem_inter.mpr ⟨hi,hj⟩) (mem_inter.mpr ⟨r.mem i,r.mem j⟩)
  exact hx (eq.symm ▸ r.atA)

private lemma Rays.onA {a} (r : Rays C A a) (hc : Pack C) (ha : A ∈ C)
    {i x} (hi : x ∈ r.B i) (hx : x ∈ A) : x = a :=
  card_le_one_iff.mp (hc.p _ (r.line i) _ ha (r.ne i))
    (mem_inter.mpr ⟨hi,hx⟩) (mem_inter.mpr ⟨r.mem i,r.atA⟩)

private lemma Rays.diff {a b} (r : Rays C A a) (c : Rays C A b) (hc : Pack C)
    (ha : A ∈ C) (hab : a ≠ b) (i j) : r.B i ≠ c.B j := by
  intro he
  exact hab (c.onA hc ha (he ▸ r.mem i) r.atA)

private lemma Rays.meet {a b} (r : Rays C A a) (c : Rays C A b) (hc : Pack C)
    (ha : A ∈ C) (hab : a ≠ b) (i j) : ∃ x ∉ A, x ∈ r.B i ∧ x ∈ c.B j := by
  have hcore : c.B j ∈ core C := by
    refine mem_filter.mpr ⟨c.line j, ?_⟩
    by_contra he
    have := (low (by simp [P43]) hc (mem_filter.mpr ⟨c.line j,he⟩) (c.mem j)).1
    simp [defect,c.full] at this
  have h := core_hit hc (r.line i) hcore (r.diff c hc ha hab i j)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(r.B i ∩ c.B j) by omega)
  obtain ⟨hr,hc'⟩ := mem_inter.mp hx
  exact ⟨x, fun hx => hab ((r.onA hc ha hr hx).symm.trans (c.onA hc ha hc' hx)),hr,hc'⟩

private lemma Rays.cross {a b} (r : Rays C A a) (c : Rays C A b) (hc : Pack C)
    (ha : A ∈ C) (hab : a ≠ b) {i j x y} (hr : x ∈ r.B i) (hs : x ∈ c.B j)
    (hr' : y ∈ r.B i) (hs' : y ∈ c.B j) : x = y :=
  card_le_one_iff.mp (hc.p _ (r.line i) _ (c.line j) (r.diff c hc ha hab i j))
    (mem_inter.mpr ⟨hr,hs⟩) (mem_inter.mpr ⟨hr',hs'⟩)

lemma getGrid (hc : Pack C) (ha : A ∈ C)
    (h : 3 ≤ #(A ∩ ({i : P43 | deg C i = 7} : Finset P43))) : Nonempty (Grid C A) := by
  obtain ⟨T,ht,ht3⟩ := exists_subset_card_eq h
  obtain ⟨a,b,d,hab,had,hbd,rfl⟩ := card_eq_three.mp ht3
  obtain ⟨r⟩ := makeRays hc ha (ht (show a ∈ ({a,b,d} : Finset P43) by simp))
  obtain ⟨c⟩ := makeRays hc ha (ht (show b ∈ ({a,b,d} : Finset P43) by simp))
  obtain ⟨s⟩ := makeRays hc ha (ht (show d ∈ ({a,b,d} : Finset P43) by simp))
  choose x off mem using r.meet c hc ha hab
  choose f hf using fun i j => s.onto (x i j) (off i j)
  have inj (i j k l) (he : x i j = x k l) : i = k ∧ j = l := by
    exact ⟨r.uniq hc (off i j) (mem i j).1 (by rw [he]; exact (mem k l).1),
      c.uniq hc (off i j) (mem i j).2 (by rw [he]; exact (mem k l).2)⟩
  refine ⟨r.B,c.B,s.B,r.inc,c.inc,s.inc,x,off,inj,?_,f,?_,?_,
    fun i j => ⟨(mem i j).1,(mem i j).2,hf i j⟩⟩
  · intro y hy
    obtain ⟨i,hi⟩ := r.onto y hy
    obtain ⟨j,hj⟩ := c.onto y hy
    exact ⟨i,j,r.cross c hc ha hab (mem i j).1 (mem i j).2 hi hj⟩
  · intro i j l he
    exact (inj i j i l (r.cross s hc ha had (mem i j).1 (hf i j) (mem i l).1
      (by rw [he]; exact hf i l))).2
  · intro j i k he
    change f i j = f k j at he
    exact (inj i j k j (c.cross s hc ha hbd (mem i j).2 (hf i j) (mem k j).2
      (by rw [he]; exact hf k j))).1

end Cap31
#print axioms Cap31.getGrid
