import Base41
open Finset
namespace P41.TD
variable (D : TD)

lemma idx {a i j z} (hi : z ∈ D.S a i) (hj : z ∈ D.S a j) : i = j := by
  by_contra h
  exact (card_pos.mpr ⟨z, mem_inter.mpr ⟨hi,hj⟩⟩).ne' (D.same a i j h)

lemma unique {a b i j z w} (hab : a ≠ b) (hi : z ∈ D.S a i) (hj : z ∈ D.S b j)
    (hi' : w ∈ D.S a i) (hj' : w ∈ D.S b j) : z = w :=
  card_le_one.mp (D.diff a b i j hab).le _ (mem_inter.mpr ⟨hi,hj⟩) _ (mem_inter.mpr ⟨hi',hj'⟩)

lemma in_all {z a i} (hi : z ∈ D.S a i) (b) (hab : a ≠ b) : ∃ j, z ∈ D.S b j := by
  let F := fun j => D.S a i ∩ D.S b j
  have hd : (↑(univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint F := by
    intro j _ k _ h
    apply disjoint_left.mpr
    intro w hj hk
    exact h (D.idx (mem_inter.mp hj).2 (mem_inter.mp hk).2)
  have he : univ.biUnion F = D.S a i := by
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hw
      exact (mem_inter.mp hj).1
    rw [card_biUnion hd,D.size]
    simp [F,fun j => D.diff a b i j hab]
  rw [← he] at hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact ⟨j,(mem_inter.mp hj).2⟩

lemma family (a : Fin 4) (ha : a ≠ 0) (hb : a ≠ 1) :
    ∃ f : Fin 6 → Equiv.Perm (Fin 6), ∃ Z : Fin 6 → Fin 6 → Fin 41,
    (∀ i x, Z i x ∈ D.S a i ∧ Z i x ∈ D.S 0 x ∧ Z i x ∈ D.S 1 (f i x)) ∧
    ∀ i j, i ≠ j → ∀ x, f i x ≠ f j x := by
  have ex (i x) : ∃ z j, z ∈ D.S a i ∧ z ∈ D.S 0 x ∧ z ∈ D.S 1 j := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (D.S a i ∩ D.S 0 x).card by rw [D.diff _ _ _ _ ha]; decide)
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    obtain ⟨j,hj⟩ := D.in_all h1 1 hb
    exact ⟨z,j,h1,h2,hj⟩
  choose Z f hf using ex
  have inj (i) : Function.Injective (f i) := by
    intro x y h
    have hm := (hf i x).2.2
    rw [h] at hm
    have eq := D.unique hb (hf i x).1 hm (hf i y).1 (hf i y).2.2
    exact D.idx (eq ▸ (hf i x).2.1 : Z i y ∈ D.S 0 x) (hf i y).2.1
  refine ⟨fun i => Equiv.ofBijective (f i) ((Fintype.bijective_iff_injective_and_card ..).mpr ⟨inj i, rfl⟩), Z, hf, ?_⟩
  intro i j hij x h
  change f i x = f j x at h
  have hm := (hf i x).2.2
  rw [h] at hm
  have eq := D.unique (show (0 : Fin 4) ≠ 1 by decide) (hf i x).2.1 hm (hf j x).2.1 (hf j x).2.2
  exact hij (D.idx (eq ▸ (hf i x).1 : Z j x ∈ D.S a i) (hf j x).1)

include D in
theorem noTD (h : ∀ (f g : Fin 6 → Equiv.Perm (Fin 6)),
    (∀ i j, i ≠ j → ∀ x, f i x ≠ f j x) → (∀ i j, i ≠ j → ∀ x, g i x ≠ g j x) →
    (∀ i j x y, f i x = g j x → f i y = g j y → x = y) → False) : False := by
  obtain ⟨f,X,hX,hf⟩ := D.family 2 (by decide) (by decide)
  obtain ⟨g,Y,hY,hg⟩ := D.family 3 (by decide) (by decide)
  apply h f g hf hg
  intro i j x y hx hy
  have eq (u) (hu : f i u = g j u) : X i u = Y j u := by
    have hm := (hX i u).2.2
    rw [hu] at hm
    exact D.unique (show (0 : Fin 4) ≠ 1 by decide) (hX i u).2.1 hm (hY j u).2.1 (hY j u).2.2
  have e := D.unique (show (2 : Fin 4) ≠ 3 by decide) (hX i x).1
    (show X i x ∈ D.S 3 j by rw [eq x hx]; exact (hY j x).1) (hX i y).1
    (show X i y ∈ D.S 3 j by rw [eq y hy]; exact (hY j y).1)
  exact D.idx (e ▸ (hX i x).2.1 : X i y ∈ D.S 0 x) (hX i y).2.1
end P41.TD
