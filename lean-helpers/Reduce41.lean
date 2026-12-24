import CWBounds
open Finset
namespace P41
abbrev Pt := Fin 41
abbrev Row := Fin 29
structure Design where
  R : Row → Finset Pt
  T : Pt → Finset Row
  inc : ∀ x y, y ∈ R x ↔ x ∈ T y
  row : ∀ x, (R x).card = 7
  col : ∀ y, (T y).card ≤ 6
  lin : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1
  dualLin : ∀ x y, x ≠ y → (T x ∩ T y).card ≤ 1

lemma mkDesign (R : Row → Finset Pt) (lin : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1) (reg : ∀ x, (R x).card = 7) :
    Nonempty Design := by
  let T := fun y => univ.filter (fun x => y ∈ R x)
  have h (x y) : y ∈ R x ↔ x ∈ T y := by simp [T]
  have dual : ∀ x y, x ≠ y → (T x ∩ T y).card ≤ 1 := by
    intro y z hne
    apply card_le_one.mpr
    intro a ha b hb
    by_contra hab
    simp [T] at ha hb
    exact hne (card_le_one.mp (lin a b hab) _ (mem_inter.mpr ⟨ha.1,hb.1⟩)
      _ (mem_inter.mpr ⟨ha.2,hb.2⟩))
  have ht (y : Pt) : (T y).card ≤ 6 := by
    let u := fun x => (R x).erase y
    have hd : (↑(T y) : Set Row).PairwiseDisjoint u := by
      intro a ha b hb hab
      apply disjoint_left.mpr
      intro z hza hzb
      exact (mem_erase.mp hza).1 (card_le_one.mp (lin a b hab) _ (mem_inter.mpr
        ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩) _
        (mem_inter.mpr ⟨(h a y).mpr ha, (h b y).mpr hb⟩))
    have hcard (x) (hx : x ∈ T y) : (u x).card = 6 := by
      rw [show u x = (R x).erase y from rfl, card_erase_of_mem ((h x y).mpr hx), reg]
    have hlt := card_le_univ ((T y).biUnion u)
    rw [card_biUnion hd, sum_congr rfl hcard, sum_const] at hlt
    simp [Pt] at hlt
    omega
  exact ⟨⟨R,T,h,reg,ht,lin,dual⟩⟩

theorem design_of_code (C : Finset (Finset Pt)) (hc : CWBounds.IsCode 41 12 7 C)
    (h : 29 ≤ C.card) : Nonempty Design := by
  obtain ⟨D, hd, he⟩ := exists_subset_card_eq h
  let e : Row ≃ D := (Fintype.equivFinOfCardEq (by simpa using he)).symm
  let R := fun i => (e i).val
  have hm i : R i ∈ C := hd (e i).property
  have hr i := hc.1 _ (hm i)
  apply mkDesign R _ hr
  intro a b hab
  have hne : R a ≠ R b := fun h => hab (e.injective (Subtype.ext h))
  have ht := (hc.2 _ (hm a) _ (hm b) hne).trans (card_union_le _ _)
  have h1 := card_sdiff_add_card_inter (R a) (R b)
  have h2 := card_sdiff_add_card_inter (R b) (R a)
  rw [inter_comm] at h2
  rw [hr] at h1 h2
  omega


theorem reduce (h : ∀ _ : Design, False) : CWBounds.UpperBound 41 12 7 28 := by
  intro C hc
  by_contra! he
  obtain ⟨P⟩ := design_of_code C hc he
  exact h P
end P41
