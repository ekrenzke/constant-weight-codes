import Inter29
import Split29
open Finset CWBounds
namespace K8

-- Both common points of u and s lie in N(y). Hence neither is low:
-- the only common neighbor there can be y itself, as the words u and s
-- already give two occurrences of any pair of their points.
theorem finish {C : Fam} {x y : P} (o : One C x) (hy : loss C y = 1)
    {u v s t : Word} (a : Duo C u v) (b : Duo C s t) (su : s ≠ u)
    (yu : y ∈ u) (ys : y ∈ s) (int2 : (N C y ∩ (u ∩ s)).card = 2)
    (cross : N C y ⊆ (u ∩ s) ∪ (v ∩ t) ∪ (univ \ low C)) : L C y = 0 := by
  have full : N C y ∩ (u ∩ s) = u ∩ s :=
    eq_of_subset_of_card_le inter_subset_right (int2.symm ▸ basic o.h a.hu b.hu su.symm)
  have no (z : P) (hz : z ∈ low C) (zu : z ∈ u) (zs : z ∈ s) : False := by
    have ne : y ≠ z := by
      intro e
      rw [e,(mem_filter.mp hz).2] at hy; contradiction
    have zn : z ∈ N C y ∩ (u ∩ s) := full.symm ▸ mem_inter.mpr ⟨zu,zs⟩
    have e := (mem_filter.mp (mem_inter.mp zn).1).2
    have sub : ({s,u} : Fam) ⊆ star (star C y) z := by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨b.hu,ys⟩,zs⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨a.hu,yu⟩,zu⟩
    have le := card_le_card sub
    simp [su] at le
    simp [E2,ne,pair,← star_card] at e
    omega
  obtain ⟨cu,_,_,_,du⟩ := splitLow o a.hu a.hv a.d
  obtain ⟨cs,_,_,_,ds⟩ := splitLow o b.hu b.hv b.d
  have dj : Disjoint (u ∩ low C) (s ∩ low C) := by
    apply disjoint_left.mpr
    intro z h k
    exact no z (mem_inter.mp h).2 (mem_inter.mp h).1 (mem_inter.mp k).1
  have all : u ∩ low C ∪ s ∩ low C = low C := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint dj,cu,cs,(lows o).1]
  apply sum_eq_zero
  intro z hz
  rcases (reg o.h hy).1 z with h|h
  · exact h
  exfalso
  rcases mem_union.mp (cross (mem_filter.mpr ⟨mem_univ z,h⟩)) with q|q
  · rcases mem_union.mp q with p|p
    · exact no z hz (mem_inter.mp p).1 (mem_inter.mp p).2
    rw [← all] at hz
    rcases mem_union.mp hz with k|k
    · exact disjoint_left.mp du (mem_inter.mp k).1 (mem_inter.mp p).1
    · exact disjoint_left.mp ds (mem_inter.mp k).1 (mem_inter.mp p).2
  · exact (mem_sdiff.mp q).2 hz
end K8
