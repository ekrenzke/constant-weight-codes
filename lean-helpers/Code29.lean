import Base29

namespace P29
open Finset

private abbrev V := Fin 29

private theorem renumber {n : ℕ} (A : Finset V) (e : Fin n ≃ A)
    (T : V → Finset B) (b : B) :
    (univ.filter fun i => b ∈ T (e i)).card = ∑ x ∈ A, if b ∈ T x then 1 else 0 := by
  rw [sum_subtype A (p := fun x => x ∈ A) (fun _ => Iff.rfl), ← e.sum_comp]
  simp

set_option maxHeartbeats 800000 in
private theorem ofPacking (W : B → Finset V) (wt : ∀ b, (W b).card = 5)
    (lin : ∀ a b, a ≠ b → (W a ∩ W b).card ≤ 1) : Nonempty Design := by
  let T := fun x : V => univ.filter fun b => x ∈ W b
  have dual (x y : V) (hne : x ≠ y) : (T x ∩ T y).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra hab
    simp [T] at ha hb
    exact hne (card_le_one.mp (lin a b hab) _ (mem_inter.mpr ⟨ha.1,hb.1⟩)
      _ (mem_inter.mpr ⟨ha.2,hb.2⟩))
  have tot : ∑ x, (T x).card = 195 := by
    calc
      _ = ∑ x : V, ∑ b : B, if x ∈ W b then 1 else 0 := by simp [T]
      _ = 195 := by rw [sum_comm]; simp [wt,B]
  let s := fun x : V => univ.erase x
  let f := fun x y => (T x ∩ T y).card
  have off (x : V) : ∑ y ∈ s x, f x y = 4 * (T x).card := by
    have full : ∑ y, f x y = (T x).card * 5 := by
      calc
        _ = ∑ y : V, ∑ b ∈ T x, if y ∈ W b then 1 else 0 := by
          apply sum_congr rfl
          intro y _
          have he : T x ∩ T y = (T x).filter fun b => y ∈ W b := by ext; simp [T]
          simp [f,he]
        _ = _ := by rw [sum_comm]; simp [wt]
    have h := sum_erase_add univ (f x) (mem_univ x)
    rw [full, show f x x = (T x).card by simp [f]] at h
    unfold s
    omega
  have bound (x : V) (y) (hy : y ∈ s x) : f x y ≤ 1 :=
    dual x y (mem_erase.mp hy).1.symm
  have size (x : V) : ∑ _ ∈ s x, (1 : ℕ) = 28 := by simp [s,V]
  have cap (x : V) : (T x).card ≤ 7 := by
    have h := sum_le_sum (bound x)
    rw [off,size] at h
    omega
  let p := fun x => (T x).card = 7
  have regular (x y : V) (hx : p x) (hxy : x ≠ y) : f x y = 1 := by
    apply (sum_eq_sum_iff_of_le (bound x)).mp _ y (mem_erase.mpr ⟨hxy.symm,mem_univ _⟩)
    rw [off,size,show (T x).card = 7 from hx]
  let A := univ.filter p
  let E := univ.filter fun x => ¬ p x
  have part : A.card + E.card = 29 := by
    simpa [V,A,E] using card_filter_add_card_filter_not (s := univ) p
  have reg (x) (hx : x ∈ A) : (T x).card = 7 := (mem_filter.mp hx).2
  have exc (x) (hx : x ∈ E) : ¬ p x := (mem_filter.mp hx).2
  have sums : A.card * 7 + ∑ x ∈ E, (T x).card = 195 := by
    have h : ∑ x ∈ A, (T x).card = A.card * 7 := by rw [sum_congr rfl reg]; simp
    rw [← h]
    exact (sum_filter_add_sum_filter_not univ p _).trans tot
  have small (x) (hx : x ∈ E) : (T x).card ≤ 6 := by
    have h : (T x).card ≠ 7 := exc x hx
    have := cap x
    omega
  have many : 21 ≤ A.card := by
    have h := sum_le_sum small
    rw [sum_const,smul_eq_mul] at h
    omega
  -- Every exceptional point meets all regular points, hence has degree at least six.
  have six (x) (hx : x ∈ E) : (T x).card = 6 := by
    have ne (y) (hy : y ∈ A) : y ≠ x := fun h => exc x hx (h ▸ reg y hy)
    have sub : A ⊆ s x := fun y hy => mem_erase.mpr ⟨ne y hy,mem_univ _⟩
    have h := sum_le_sum_of_subset (f := f x) sub
    have hr (y) (hy : y ∈ A) : f x y = 1 := by
      rw [show f x y = f y x by simp [f,inter_comm]]
      exact regular y x (reg y hy) (ne y hy)
    rw [off,sum_congr rfl hr,sum_const,smul_eq_mul] at h
    have := small x hx
    omega
  rw [sum_congr rfl six,sum_const,smul_eq_mul] at sums
  let a : R ≃ A := (Fintype.equivFinOfCardEq (by simpa using (show A.card = 21 by omega))).symm
  let e : F ≃ E := (Fintype.equivFinOfCardEq (by simpa using (show E.card = 8 by omega))).symm
  refine ⟨⟨fun i => T (a i), fun i => T (e i), fun i => reg _ (a i).property,
    fun i => six _ (e i).property, ?_, ?_, ?_, ?_⟩⟩
  · exact fun i j hij => regular _ _ (reg _ (a i).property)
      (fun h => hij (a.injective (Subtype.ext h)))
  · intro i j
    apply regular _ _ (reg _ (a i).property)
    intro he
    have h := reg _ (a i).property
    rw [he,six _ (e j).property] at h
    exact (by decide : (6 : ℕ) ≠ 7) h
  · exact fun i j hij => dual _ _ (fun h => hij (e.injective (Subtype.ext h)))
  · intro b
    rw [renumber A a T b,renumber E e T b]
    refine (sum_filter_add_sum_filter_not univ p _).trans ?_
    simp [T,wt]

theorem designOfCode (C : Finset (Finset (Fin 29))) (hc : CWBounds.IsCode 29 8 5 C)
    (hs : 38 < C.card) : Nonempty Design := by
  obtain ⟨D, hd, he⟩ := exists_subset_card_eq (show 39 ≤ C.card from hs)
  let e : B ≃ D := (Fintype.equivFinOfCardEq (by simpa using he)).symm
  let W := fun i => (e i).val
  have hm i : W i ∈ C := hd (e i).property
  have hr i := hc.1 _ (hm i)
  apply ofPacking W hr
  intro a b hab
  have hne : W a ≠ W b := fun h => hab (e.injective (Subtype.ext h))
  have ht := (hc.2 _ (hm a) _ (hm b) hne).trans (card_union_le _ _)
  have h1 := card_sdiff_add_card_inter (W a) (W b)
  have h2 := card_sdiff_add_card_inter (W b) (W a)
  rw [inter_comm] at h2
  rw [hr] at h1 h2
  omega
end P29
