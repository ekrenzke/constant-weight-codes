import Code29
import Relation29
import Lower29

theorem s29_8_5 : CWBounds.UpperBound 29 8 5 38 := by
  intro C hc
  by_contra! hs
  obtain ⟨D⟩ := P29.designOfCode C hc hs
  exact D.impossible D.relBig


namespace CWJohnson
open CWBounds Finset

/-- After fixing one coordinate to a given bit, the remaining code inherits
the corresponding upper bound on its cardinality. -/
theorem slice {n d w u k : ℕ} (h : UpperBound n d w u)
    {C : Finset (Finset (Fin (n+1)))} (hc : IsCode (n+1) d (w+k) C) (p : Fin (n+1)) :
    (C.filter (fun A => (if p ∈ A then 1 else 0) = k)).card ≤ u := by
  let S := C.filter (fun A => (if p ∈ A then 1 else 0) = k)
  let f (A : Finset (Fin (n+1))) := univ.filter (fun i : Fin n => p.succAbove i ∈ A)
  have fe (A : Finset (Fin (n+1))) : (f A).map p.succAboveEmb = A.erase p := by
    ext x
    rw [mem_map, mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.succAbove_ne p i, (mem_filter.mp hi).2⟩
    · rintro ⟨hxp,hx⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxp
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have heq {A B} (ha : A ∈ S) (hb : B ∈ S) : p ∈ A ↔ p ∈ B := by
    have hea := (mem_filter.mp ha).2
    have heb := (mem_filter.mp hb).2
    by_cases hpa : p ∈ A <;> by_cases hpb : p ∈ B <;> simp_all only [ite_true,ite_false] <;> omega
  have inj : Set.InjOn f ↑S := by
    intro A ha B hb he
    change f A = f B at he
    have hm : A.erase p = B.erase p := by rw [← fe, ← fe, he]
    ext x
    by_cases hxp : x = p
    · simpa [hxp] using heq ha hb
    · simpa [hxp] using (show x ∈ A.erase p ↔ x ∈ B.erase p by rw [hm])
  rw [← card_image_iff.mpr inj]
  apply h
  constructor
  · intro X hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hA,hk⟩ := mem_filter.mp ha
    have hw := hc.1 A hA
    rw [← card_map (f:=p.succAboveEmb), fe]
    by_cases hp : p ∈ A
    · rw [card_erase_of_mem hp]; simp [hp] at hk; omega
    · rw [erase_eq_of_notMem hp]; simp [hp] at hk; omega
  · intro X hx Y hy hne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    have hd := hc.2 A (mem_filter.mp ha).1 B (mem_filter.mp hb).1 (fun h => hne (congrArg f h))
    rw [← card_map (f:=p.succAboveEmb), map_union, Finset.map_sdiff, Finset.map_sdiff, fe, fe]
    have hm : (A.erase p \ B.erase p) ∪ (B.erase p \ A.erase p) = (A \ B) ∪ (B \ A) := by
      ext x
      by_cases hx : x = p
      · simp [hx,heq ha hb]
      · simp [hx]
    rwa [hm]

theorem j1 {n d w u v : ℕ} (h : UpperBound n d w u) (hv : (n+1)*u < (v+1)*(w+1)) :
    UpperBound (n+1) d (w+1) v := by
  intro C hc
  have ht : ∑ p : Fin (n+1), (C.filter (fun A => p ∈ A)).card = C.card * (w+1) := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A ha
    rw [← card_filter, filter_mem_eq_inter, univ_inter, hc.1 A ha]
  have hs := sum_le_card_nsmul univ (fun p => (C.filter (fun A => p ∈ A)).card) u
    (fun p _ => by simpa using slice (k:=1) h hc p)
  rw [ht, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (hs.trans_lt hv) (Nat.zero_le _))

theorem j2 {n d w u v : ℕ} (h : UpperBound n d w u) (hv : (n+1)*u < (v+1)*(n+1-w)) :
    UpperBound (n+1) d w v := by
  intro C hc
  have ht : ∑ p : Fin (n+1), (C.filter (fun A => p ∉ A)).card = C.card * (n+1-w) := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro A ha
    rw [← card_filter]
    have hf : univ.filter (· ∉ A) = univ \ A := by ext; simp
    rw [hf, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc.1 A ha]
  have hs := sum_le_card_nsmul univ (fun p => (C.filter (fun A => p ∉ A)).card) u
    (fun p _ => by simpa using slice (k:=0) h hc p)
  rw [ht, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right (hs.trans_lt hv) (Nat.zero_le _))

end CWJohnson

theorem s30_8_6 : CWBounds.UpperBound 30 8 6 190 := by
  apply CWJohnson.j1 (u:=38) _ (by decide)
  exact s29_8_5

theorem s31_8_7 : CWBounds.UpperBound 31 8 7 841 := by
  apply CWJohnson.j1 (u:=190) _ (by decide)
  exact s30_8_6

theorem solution : CWBounds.UpperBound 32 8 8 3364 := by
  apply CWJohnson.j1 (u:=841) _ (by decide)
  exact s31_8_7
