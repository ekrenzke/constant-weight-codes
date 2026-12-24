import Lay24
import Hole24

namespace Rook
open Finset SmallLeave
set_option maxHeartbeats 1600000

-- Rows through one of the two distinguished points, omitting the other.
structure Pencil24 (x y : Y) (f : R → Word) : Prop where
  sz : ∀ i, #(f i) = 5
  near : ∀ i, x ∈ f i
  far : ∀ i, y ∉ f i
  apart : ∀ i j, i ≠ j → #(f i ∩ f j) ≤ 1

namespace Pencil24
variable {x y : Y} {f g : R → Word}

theorem exists_lines {L : Code} (p : Pack24 L) (h : deg L {x} = 5) (z : deg L {x,y} = 0) :
    ∃ f : R → Word, Pencil24 x y f ∧ ∀ i, f i ∈ L := by
  let T := L.filter ({x} ⊆ ·)
  let e := Fintype.equivFinOfCardEq (α := ↥T) (n := 5) (by rw [Fintype.card_coe]; exact h)
  let f := fun i : R => (e.symm i).val
  have E (i : R) : f i ∈ L ∧ x ∈ f i := by
    simpa [f,T] using (show f i ∈ T from (e.symm i).property)
  refine ⟨f, ⟨fun i => p.size _ (E i).1, fun i => (E i).2, ?_, ?_⟩, fun i => (E i).1⟩
  · intro i hy
    have h' : f i ∈ L.filter ({x,y} ⊆ ·) := mem_filter.mpr ⟨(E i).1, insert_subset_iff.mpr ⟨(E i).2, singleton_subset_iff.mpr hy⟩⟩
    exact (card_pos.mpr ⟨_,h'⟩).ne' z
  · intro i j ne
    exact p.sep _ (E i).1 _ (E j).1 (fun q => ne (e.symm.injective (Subtype.ext q)))

def strip (x : Y) (f : R → Word) (i : R) := (f i).erase x

theorem only (P : Pencil24 x y f) (i j : R) (ne : i ≠ j) {t : Y}
    (a : t ∈ f i) (b : t ∈ f j) : t = x :=
  card_le_one.mp (P.apart i j ne) _ (mem_inter.mpr ⟨a,b⟩) _ (mem_inter.mpr ⟨P.near i,P.near j⟩)

theorem disj (P : Pencil24 x y f) (i j : R) (ne : i ≠ j) :
    Disjoint (strip x f i) (strip x f j) := by
  rw [disjoint_left]
  intro t a b
  exact (mem_erase.mp a).1 (P.only i j ne (mem_of_mem_erase a) (mem_of_mem_erase b))

theorem size (P : Pencil24 x y f) (i : R) : #(strip x f i) = 4 := by
  rw [strip,card_erase_of_mem (P.near i),P.sz]

theorem total (P : Pencil24 x y f) : #(univ.biUnion (strip x f)) = 20 := by
  rw [card_biUnion (fun i _ j _ => P.disj i j)]
  simp [P.size,R]

theorem avoids (P : Pencil24 x y f) : univ.biUnion (strip x f) ⊆ univ \ {x,y} := by
  intro t h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  obtain ⟨ne,a⟩ := mem_erase.mp hi
  have ne' : t ≠ y := by rintro rfl; exact P.far i a
  simp [ne,ne']

theorem cross (P : Pencil24 x y f) (Q : Pencil24 y x g) (i j : R) :
    strip x f i ∩ strip y g j = f i ∩ g j := by
  ext t
  simp only [strip,mem_inter,mem_erase]
  constructor
  · exact fun h => ⟨h.1.2,h.2.2⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨by rintro rfl; exact Q.far j b,a⟩,⟨by rintro rfl; exact P.far i a,b⟩⟩

theorem meet (P : Pencil24 x y f) (Q : Pencil24 y x g) (i : R) :
    #(strip x f i ∩ univ.biUnion (strip y g)) = ∑ j, #(f i ∩ g j) := by
  rw [inter_biUnion, card_biUnion]
  · simp_rw [P.cross Q]
  · exact fun j _ k _ ne => (Q.disj j k ne).mono inter_subset_right inter_subset_right

theorem miss (P : Pencil24 x y f) (Q : Pencil24 y x g) (i : R) :
    ∃ j, #(f i ∩ g j) = 0 := by
  by_contra! h
  have t := sum_le_sum (s:=univ) fun j _ => Nat.one_le_iff_ne_zero.mpr (h j)
  rw [← P.meet Q] at t
  have := t.trans (card_le_card inter_subset_left)
  simp [P.size,R] at this

theorem count (P : Pencil24 x y f) (Q : Pencil24 y x g) :
    #(univ.biUnion (strip x f) ∩ univ.biUnion (strip y g)) = ∑ i, ∑ j, #(f i ∩ g j) := by
  rw [biUnion_inter, card_biUnion]
  · simp_rw [P.meet Q]
  · exact fun i _ j _ ne => (P.disj i j ne).mono inter_subset_left inter_subset_left

theorem bound (P : Pencil24 x y f) (Q : Pencil24 y x g) (ne : x ≠ y)
    (sep : ∀ i j, #(f i ∩ g j) ≤ 1) :
    let H := univ.filter (fun t : R × R => #(f t.1 ∩ g t.2) = 0)
    5 ≤ #H ∧ #H ≤ 6 := by
  have z := card_union_add_card_inter (univ.biUnion (strip x f)) (univ.biUnion (strip y g))
  rw [P.total,Q.total] at z
  have a := card_le_card (union_subset P.avoids (show univ.biUnion (strip y g) ⊆ univ \ {x,y} by
    rw [pair_comm]; exact Q.avoids))
  rw [card_sdiff_of_subset (subset_univ _),card_pair ne,card_univ,Fintype.card_fin] at a
  have b := card_le_card (inter_subset_left (s₁:=univ.biUnion (strip x f)) (s₂:=univ.biUnion (strip y g)))
  rw [P.total] at b
  let d := fun t : R × R => #(f t.1 ∩ g t.2)
  have eq : ∑ t, d t = #(univ.biUnion (strip x f) ∩ univ.biUnion (strip y g)) := by
    rw [P.count Q,← univ_product_univ,sum_product]
  have t := card_filter_add_card_filter_not (s:=(univ : Finset (R × R))) (fun i => d i = 0)
  have e : #{i | ¬ d i = 0} = ∑ t, d t := by
    rw [card_filter]; refine sum_congr rfl ?_
    intro i _; have u : d i ≤ 1 := sep _ _; split <;> omega
  rw [e,eq,card_univ,Fintype.card_prod,Fintype.card_fin] at t
  change 5 ≤ #{i | d i = 0} ∧ #{i | d i = 0} ≤ 6
  omega
end Pencil24
end Rook
