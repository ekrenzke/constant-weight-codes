import Dis29
open Finset CWBounds
namespace K8
set_option maxHeartbeats 600000

theorem splitLow {C : Fam} {x : P} (o : One C x) {u v : Word} (hu : u ∈ C) (hv : v ∈ C) (d : D u v = 2) :
    (u ∩ low C).card = 2 ∧ low C ⊆ u ∪ v ∧ (∀ w ∈ C, w ≠ v → D u w = 0) ∧ x ∉ u ∧ Disjoint u v := by
  have ne : u ≠ v := by
    rintro rfl
    simp [D,cap,dot,o.h.1 u hu] at d
  have ds : Disjoint u v := disjoint_iff_inter_eq_empty.mpr (by
    apply card_eq_zero.mp
    simp only [D,cap,ite_eq_right ne,dot] at d; omega)
  have dv : D v u = 2 := by simpa [D,cap,dot,ne,Ne.symm ne,inter_comm v u] using d
  obtain ⟨count,two,full⟩ := lows o
  have bound (a b : Word) (ha : a ∈ C) (hb : b ∈ C) (e : D a b = 2) :
      2 ≤ ∑ z ∈ C, D a z ∧ ∑ z ∈ C, D a z ≤ ((a ∩ low C).card : ℤ) := by
    constructor
    · rw [← e]
      exact single_le_sum (f := D a) (fun y hy => sub_nonneg.mpr (dot_le o.h a ha y hy)) hb
    rw [NF.row o.h o.hc ha]
    have aux (y : P) (_ : y ∈ a) : loss C y - 1 ≤ if y ∈ low C then 1 else 0 := by
      by_cases h : y = x
      · subst y; simp [low,o.hx]
      rcases two y h with r|r <;> simp [low,r]
    simpa [← filter_mem_eq_inter] using sum_le_sum aux
  obtain ⟨a,b⟩ := bound u v hu hv d
  obtain ⟨c,f⟩ := bound v u hv hu dv
  have eq : ((u ∪ v) ∩ low C).card = (u ∩ low C).card + (v ∩ low C).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint (ds.mono inter_subset_left inter_subset_left)]
  have sub : (u ∪ v) ∩ low C ⊆ low C := inter_subset_right
  have lim := card_le_card sub
  have cu : (u ∩ low C).card = 2 := by omega
  refine ⟨cu,?_,?_,?_,ds⟩
  · have h := eq_of_subset_of_card_le sub (by omega)
    exact h ▸ (inter_subset_left : (u ∪ v) ∩ low C ⊆ u ∪ v)
  · intro w hw h
    have pos (z : Word) (hz : z ∈ C) : 0 ≤ D u z := sub_nonneg.mpr (dot_le o.h u hu z hz)
    have le := single_le_sum (f := D u) (s := C.erase v) (fun y hy => pos y (mem_of_mem_erase hy)) (mem_erase.mpr ⟨h, hw⟩)
    have := sum_erase_add _ (D u) hv
    have := pos w hw
    omega
  · intro h
    have := full u (mem_filter.mpr ⟨hu,h⟩)
    omega
end K8
