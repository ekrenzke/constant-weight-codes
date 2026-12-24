import Seven31
import Latin31
open Finset ExtendPlane
namespace Cap31
variable {C : Finset (Finset P43)} {A B D : Finset P43}

private lemma sixOff (hc : Pack C) (ha : A ∈ C) (hb : B ∈ C) (hne : B ≠ A)
    {x : P43} (hx : x ∈ B) (hd : deg C x = 7) : #(B \ A) = 6 := by
  have co : B ∈ core C := by
    refine mem_filter.mpr ⟨hb, ?_⟩
    by_contra ne
    have := low (by simp [P43]) hc (mem_filter.mpr ⟨hb, ne⟩) hx
    simp [defect, hd] at this
  have hi := core_hit hc ha co hne.symm
  rw [card_sdiff, hi, hc.w _ hb]

private lemma gridCover (hc : Pack C) (ha : A ∈ C) (G : Grid C A) {i j : F6}
    (hb : B ∈ C) (hx : G.x i j ∈ B) (hd : deg C (G.x i j) = 7)
    (f g : F6 → F6) (hin : ∀ a b, f a = f b → g a = g b → a = b)
    (hh : ∀ a, G.x (f a) (g a) ∈ B) : ∃ a, f a = i ∧ g a = j := by
  let z := fun a => G.x (f a) (g a)
  have zi : Function.Injective z := by
    intro a b e
    obtain ⟨l,r⟩ := G.inj (f a) (g a) (f b) (g b) e
    exact hin _ _ l r
  have eq : univ.image z = B \ A := by
    apply eq_of_subset_of_card_le
    · rintro x hx'
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx'
      exact mem_sdiff.mpr ⟨hh a, G.off _ _⟩
    · rw [sixOff hc ha hb (by rintro rfl; exact G.off i j hx) hx hd, card_image_of_injective _ zi]
      simp [F6]
  obtain ⟨a,_,e⟩ := mem_image.mp (eq.symm ▸ (show G.x i j ∈ B \ A from mem_sdiff.mpr ⟨hx,G.off i j⟩) : G.x i j ∈ univ.image z)
  exact ⟨a, G.inj _ _ _ _ e⟩

private lemma uniqueMeet (hc : Pack C) (hb : B ∈ C) (hd : D ∈ C) (hne : B ≠ D)
    {x y : P43} (hx : x ∈ B) (hx' : x ∈ D) (hy : y ∈ B) (hy' : y ∈ D) : x = y :=
  card_le_one_iff.mp (hc.p _ hb _ hd hne) (mem_inter.mpr ⟨hx,hx'⟩) (mem_inter.mpr ⟨hy,hy'⟩)

private lemma otherLine (hc : Pack C) (ha : A ∈ C) (G : Grid C A) {i j : F6}
    (hb : B ∈ C) (hx : G.x i j ∈ B) (hd : deg C (G.x i j) = 7)
    (hr : B ≠ G.r i) (hl : B ≠ G.c j) (hs : B ≠ G.s (G.f i j)) :
    (∀ a, B ≠ G.r a) ∧ (∀ a, B ≠ G.c a) ∧ (∀ a, B ≠ G.s a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a e
    obtain ⟨_,rfl,_⟩ := gridCover hc ha G hb hx hd (fun _ => a) id (fun _ _ _ l => l)
      (fun b => e.symm ▸ (G.hit a b).1)
    exact hr e
  · intro a e
    obtain ⟨_,_,rfl⟩ := gridCover hc ha G hb hx hd id (fun _ => a) (fun _ _ l _ => l)
      (fun b => e.symm ▸ (G.hit b a).2.1)
    exact hl e
  · intro a e
    have sur (b) : ∃ c, G.f b c = a := Finite.surjective_of_injective (G.row b) a
    choose g hg using sur
    have mem (b) : G.x b (g b) ∈ B := by
      rw [e, ← hg b]; exact (G.hit _ _).2.2
    obtain ⟨b,hi,hj⟩ := gridCover hc ha G hb hx hd id g (fun _ _ l _ => l) mem
    exact hs (by rw [← hi, ← hj]; exact e.trans (congrArg G.s (hg b).symm))

private lemma makeT (hc : Pack C) (ha : A ∈ C) (G : Grid C A) {i j : F6}
    (hb : B ∈ C) (hx : G.x i j ∈ B) (hd : deg C (G.x i j) = 7)
    (hr : B ≠ G.r i) (hl : B ≠ G.c j) (hs : B ≠ G.s (G.f i j)) :
    ∃ t : F6 → F6, Function.Injective t ∧ Function.Injective (fun r => G.f r (t r)) ∧
      t i = j ∧ ∀ r, G.x r (t r) ∈ B := by
  obtain ⟨nr,nc,ns⟩ := otherLine hc ha G hb hx hd hr hl hs
  have z (r a b) (h1 : G.x r a ∈ B) (h2 : G.x r b ∈ B) : G.x r a = G.x r b :=
    uniqueMeet hc hb (G.rr r).1 (nr r) h1 (G.hit r a).1 h2 (G.hit r b).1
  have ex (p : ↥(B \ A)) : ∃ r c, G.x r c = p.val := G.onto p.val (mem_sdiff.mp p.property).2
  choose R J H using ex
  have inj : Function.Injective R := by
    intro p q ep
    apply Subtype.ext
    have h1 := (mem_sdiff.mp p.property).1
    have h2 := (mem_sdiff.mp q.property).1
    rw [← H p] at h1 ⊢
    rw [← H q, ← ep] at h2 ⊢
    exact z _ _ _ h1 h2
  have six := sixOff hc ha hb (by rintro rfl; exact G.off i j hx) hx hd
  have bij : Function.Bijective R := (Fintype.bijective_iff_injective_and_card R).mpr
    ⟨inj, by rw [Fintype.card_coe, six]; rfl⟩
  choose p hp using bij.surjective
  let t (r) := J (p r)
  have ht (r) : G.x r (t r) ∈ B := by
    have u := H (p r)
    rw [hp r] at u
    exact u.symm ▸ (mem_sdiff.mp (p r).property).1
  refine ⟨t, ?_, ?_, (G.inj _ _ _ _ (z i _ _ (ht i) hx)).2, ht⟩
  · intro a b e
    have u := uniqueMeet hc hb (G.cc (t a)).1 (nc _) (ht a) (G.hit _ _).2.1 (ht b)
      (by rw [e]; exact (G.hit _ _).2.1)
    exact (G.inj _ _ _ _ u).1
  · intro a b e
    change G.f a (t a) = G.f b (t b) at e
    have u := uniqueMeet hc hb (G.ss (G.f a (t a))).1 (ns _) (ht a) (G.hit _ _).2.2 (ht b)
      (by rw [e]; exact (G.hit _ _).2.2)
    exact (G.inj _ _ _ _ u).1

/-- At a full cell, at least four lines other than its row, column and symbol pass
through the cell. Each induces a transversal, and they meet only at this cell. -/
lemma fullTrans (hc : Pack C) (ha : A ∈ C) (G : Grid C A) (i j : F6)
    (h : deg C (G.x i j) = 7) : Good G.f i j := by
  let U := ({G.r i, G.c j, G.s (G.f i j)} : Finset (Finset P43))
  let E := link C (G.x i j) \ U
  have u : #U ≤ 3 := by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (by
      have := card_insert_le (G.c j) {G.s (G.f i j)}
      simpa using this))
  have le : Fintype.card (Fin 4) ≤ Fintype.card ↥E := by
    rw [Fintype.card_fin, Fintype.card_coe]
    apply le_trans _ (le_card_sdiff U _)
    have he : #(link C (G.x i j)) = 7 := by unfold deg at h; unfold link; omega
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let L (a : Fin 4) := (e a).val
  have eL (a) : L a ∈ C ∧ G.x i j ∈ L a := mem_filter.mp (mem_sdiff.mp (e a).property).1
  have tt (a) : ∃ t : F6 → F6, Function.Injective t ∧ Function.Injective (fun r => G.f r (t r)) ∧
      t i = j ∧ ∀ r, G.x r (t r) ∈ L a := by
    have u' : L a ∉ U := (mem_sdiff.mp (e a).property).2
    simp only [U, mem_insert, mem_singleton, not_or] at u'
    exact makeT hc ha G (eL a).1 (eL a).2 h u'.1 u'.2.1 u'.2.2
  choose t ht using tt
  refine ⟨t, fun a => (ht a).1, fun a => (ht a).2.1, fun a => (ht a).2.2.1, ?_⟩
  intro r hr a b eq
  change t a r = t b r at eq
  by_contra n
  have ne : L a ≠ L b := fun m => n (e.injective (Subtype.ext m))
  have m := uniqueMeet hc (eL a).1 (eL b).1 ne ((ht a).2.2.2 r)
    (by rw [eq]; exact (ht b).2.2.2 r) (eL a).2 (eL b).2
  exact hr (G.inj _ _ _ _ m).1
end Cap31
