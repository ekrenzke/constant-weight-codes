import CWBounds

open Finset CWBounds
namespace CliqueLeave

variable {n : ℕ} (C : Finset (Finset (Fin n)))

def mult (A : Finset (Fin n)) := #{B ∈ C | A ⊆ B}

def bound (k u : ℕ) := ∀ A : Finset (Fin n), #A = k → mult C A ≤ u

lemma pack (hc : IsCode n 6 6 C) : bound C 4 1 := by
  intro S hs
  apply card_le_one.mpr
  intro X hX Y hY
  simp only [mem_filter] at hX hY
  by_contra h
  have := (hc.2 X hX.1 Y hY.1 h).trans (card_union_le _ _)
  have hx := card_sdiff_add_card_inter X Y
  have hy := card_sdiff_add_card_inter Y X
  rw [inter_comm] at hy
  have hxy := card_le_card (subset_inter hX.2 hY.2)
  have := hc.1 X hX.1
  have := hc.1 Y hY.1
  omega

/-- Sum the deficits at all one-point extensions, padded by zeros at repeated points. -/
lemma extSum (hc : IsCode n 6 6 C) {k u : ℕ} (hb : bound C (k+1) u)
    {A : Finset (Fin n)} (ha : #A = k) :
    (∑ x, if x ∈ A then 0 else u - mult C (insert x A)) + (6-k) * mult C A = (n-k)*u := by
  have h1 : (∑ x ∈ univ \ A, mult C (insert x A)) = (6-k) * mult C A := by
    simp only [mult, card_filter]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro B hB
    by_cases h : A ⊆ B
    · simp only [insert_subset_iff, h, and_true, ite_true, mul_one]
      have e : {x ∈ univ \ A | x ∈ B} = B \ A := by ext; simp [and_comm]
      rw [← card_filter, e, card_sdiff_of_subset h, hc.1 B hB, ha]
    · simp [insert_subset_iff, h]
  have h2 : (∑ x, if x ∈ A then 0 else u - mult C (insert x A)) =
      ∑ x ∈ univ \ A, (u - mult C (insert x A)) := by
    rw [sdiff_eq_filter, sum_filter]
    simp
  rw [h2, ← h1, ← sum_add_distrib, sum_const_nat (m:=u)]
  · simp [card_sdiff_of_subset, ha]
  · intro x hx
    exact Nat.sub_add_cancel (hb _ (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2, ha]))

lemma step (hc : IsCode n 6 6 C) {k u r : ℕ} (hb : bound C (k+1) u)
    (h : (n-k)*u < (6-k)*(r+1)) : bound C k r := by
  intro A ha
  have := extSum C hc hb ha
  by_contra! h'
  have := Nat.mul_le_mul_left (6-k) (show r+1 ≤ mult C A by omega)
  omega


/-- If every vertex has weighted degree three, and every edge has its
weight accounted for by triangles, the graph consists of 4-cliques. -/
lemma cliques (s : Fin n → Fin n → ℕ) (t : Fin n → Fin n → Fin n → ℕ)
    (hs : ∀ x y, s x y = s y x) (h0 : ∀ x, s x x = 0)
    (ht : ∀ x y z, t x y z = t y x z) (hu : ∀ x y z, t x y z = t x z y)
    (hd : ∀ x, ∑ y, s x y = 3) (hw : ∀ x y, ∑ z, t x y z = 4*s x y) :
    4 ∣ n := by
  have one (x y z) : t x y z ≤ 4*s x y := by
    rw [← hw]
    exact single_le_sum (f := t x y) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have zero (x y) : t x y y = 0 := by
    rw [ht, hu]
    have := one y y x
    rw [h0] at this
    omega
  have small (x y) : s x y ≤ 1 := by
    have h : (∑ z, (t x y z + if z = y then 4*s x y else 0)) ≤ ∑ z, 4*s x z := by
      apply sum_le_sum
      intro z _
      split
      · subst z; rw [zero, zero_add]
      · rw [add_zero, hu]; apply one
    rw [sum_add_distrib, hw, ← mul_sum, hd] at h
    simp at h
    omega
  have tri (x y z) (hxy : 0 < s x y) (hxz : 0 < s x z) (hne : y ≠ z) :
      0 < s y z := by
    by_contra! hz
    have t0 : t x y z = 0 := by
      rw [ht, hu]
      have := one y z x
      omega
    have h : (∑ a, (t x y a + t x z a + (if a = y then 4*s x y else 0) +
        (if a = z then 4*s x z else 0))) ≤ ∑ a, 4*s x a := by
      apply sum_le_sum
      intro a _
      by_cases hy : a = y
      · subst a; simp [hne, zero, hu x z y, t0]
      by_cases ha : a = z
      · subst a; simp [hy, zero, t0]
      simp only [hy, ha, ite_false, add_zero]
      rw [hu x y, hu x z, ← hw]
      have := sum_le_sum_of_subset (s := ({y,z} : Finset (Fin n)))
        (f := t x a) (subset_univ _)
      simpa [hne] using this
    simp only [sum_add_distrib, hw, ← mul_sum, hd] at h
    simp at h
    omega
  let N (x : Fin n) := univ.filter (fun y => y = x ∨ 0 < s x y)
  have mem (x y) : y ∈ N x ↔ y = x ∨ 0 < s x y := by simp [N]
  have size (x) : #(N x) = 4 := by
    have h : #(N x) = ∑ y, ((if y = x then 1 else 0) + s x y) := by
      unfold N
      rw [card_filter]
      apply sum_congr rfl
      intro y _
      have := small x y
      by_cases hy : y = x
      · subst y; simp [h0]
      simp only [hy, false_or, ite_false, zero_add]
      split <;> omega
    rw [h, sum_add_distrib, hd]
    simp
  have same (x y) : N y = N x ↔ y ∈ N x := by
    constructor
    · intro h; rw [← h, mem]; exact Or.inl rfl
    intro h
    apply eq_of_subset_of_card_le _ (by rw [size,size])
    intro z hz
    rw [mem] at h hz ⊢
    rcases h with rfl|h
    · exact hz
    rcases hz with rfl|hz
    · exact Or.inr h
    by_cases e : z = x
    · exact Or.inl e
    right
    exact tri y x z (by rwa [hs]) hz (Ne.symm e)
  have hf : ∀ S ∈ univ.image N, #{x | N x = S} = 4 := by
    intro S hS
    obtain ⟨y,_,rfl⟩ := mem_image.mp hS
    have e : univ.filter (fun x => N x = N y) = N y := by ext; simp [same]
    rw [e,size]
  have h := card_eq_sum_card_fiberwise (s:=univ) (t:=univ.image N) (f:=N)
    (fun x hx => mem_image_of_mem N hx)
  rw [card_univ, Fintype.card_fin, sum_const_nat hf] at h
  exact ⟨_, h.trans (Nat.mul_comm _ _)⟩

end CliqueLeave
open CliqueLeave

theorem solution : CWBounds.UpperBound 38 6 6 4635 := by
  intro C hc
  by_contra! h
  have h3 : bound C 3 11 := step C hc (pack C hc) (by decide)
  have h2 : bound C 2 99 := step C hc h3 (by decide)
  have h1 : bound C 1 732 := step C hc h2 (by decide)
  have sat (x : Fin 38) : mult C {x} = 732 := by
    have hsum := extSum C hc h1 (card_empty (α:=Fin 38))
    have hz : mult C ∅ = #C := by simp [mult]
    simp only [notMem_empty, ite_false, hz] at hsum
    have hle := single_le_sum (s:=univ) (f:=fun y => 732 - mult C (insert y ∅))
      (fun _ _ => Nat.zero_le _) (mem_univ x)
    have := h1 {x} (by simp)
    rw [insert_empty_eq] at hle
    omega
  let s (x y : Fin 38) := if x = y then 0 else 99 - mult C {x,y}
  let t (x y z : Fin 38) := if x = y ∨ x = z ∨ y = z then 0 else 11 - mult C {x,y,z}
  apply (show ¬ (4 ∣ 38) by decide)
  apply cliques s t
  · intro x y
    have he : ({x,y} : Finset _) = {y,x} := by ext; simp [or_comm]
    simp only [s, he, eq_comm (a:=x) (b:=y)]
  · intro x; simp [s]
  · intro x y z
    have he : ({x,y,z} : Finset _) = {y,x,z} := by ext; simp; tauto
    have hf : (x = y ∨ x = z ∨ y = z) ↔ (y = x ∨ y = z ∨ x = z) := by grind
    simp only [t, he, hf]
  · intro x y z
    have he : ({x,y,z} : Finset _) = {x,z,y} := by ext; simp [or_comm]
    have hf : (x = y ∨ x = z ∨ y = z) ↔ (x = z ∨ x = y ∨ z = y) := by grind
    simp only [t, he, hf]
  · intro x
    have he := extSum C hc h2 (card_singleton x)
    rw [sat] at he
    have eq : ∑ y, s x y = ∑ y, if y ∈ ({x} : Finset _) then 0 else 99 - mult C (insert y {x}) := by
      apply sum_congr rfl
      intro y _
      have hxy : ({x,y} : Finset _) = {y,x} := by ext; simp [or_comm]
      simp only [s, hxy, mem_singleton, eq_comm (a:=x) (b:=y)]
    rw [eq]
    omega
  · intro x y
    by_cases hxy : x = y
    · simp [t, s, hxy]
    have he := extSum C hc h3 (show #({x,y} : Finset _) = 2 by simp [hxy])
    have eq : ∑ z, t x y z = ∑ z, if z ∈ ({x,y} : Finset _) then 0 else 11 - mult C (insert z {x,y}) := by
      apply sum_congr rfl
      intro z _
      have hxyz : ({x,y,z} : Finset _) = {z,x,y} := by ext; simp; tauto
      simp only [t, hxyz, hxy, false_or, mem_insert, mem_singleton, eq_comm (a:=z)]
    rw [eq]
    simp only [s, hxy, ite_false]
    omega
#print axioms solution
