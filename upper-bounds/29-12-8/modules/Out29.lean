import Inter29
import Neigh29
import Split29
open Finset CWBounds
namespace K8

private theorem ncard {C : Fam} {x y : P} (o : One C x) (hy : loss C y = 1) (w : Word) :
    ((N C y ∩ w).card : ℤ) = ∑ z ∈ w, E2 C y z := by
  have eq : N C y ∩ w = w.filter (fun z => E2 C y z = 1) := by
    ext z; simp [N,and_comm]
  rw [eq, ← sum_boole]
  apply sum_congr rfl; intro z _
  rcases (reg o.h hy).1 z with h|h <;> simp [h]

private theorem dn {C : Fam} {x y : P} (o : One C x) (hy : loss C y = 1)
    {u v : Word} (a : Duo C u v) :
    ((N C y ∩ u).card : ℤ) = (if y ∈ v then 2 else 0) + 2 := by
  rw [ncard o hy,AE2 o.h a.hu y,hy]
  have q := (splitLow o a.hu a.hv a.d).2.2.1
  have eq : ∑ w ∈ star C y, D u w = if y ∈ v then 2 else 0 := by
    by_cases h : y ∈ v
    · rw [sum_eq_single_of_mem v (show v ∈ star C y by simp [star,a.hv,h])]
      · simp [h,a.d]
      intro w hw ne; exact q w (mem_filter.mp hw).1 ne
    rw [if_neg h]
    apply sum_eq_zero; intro w hw
    apply q w (mem_filter.mp hw).1
    rintro rfl; exact h (mem_filter.mp hw).2
  rw [eq]; ring

theorem outs {C : Fam} {x y : P} (o : One C x) (hy : loss C y = 1)
    {u v : Word} (a : Duo C u v) (yu : y ∈ u) :
    (N C y ∩ u).card = 2 ∧ (N C y ∩ v).card = 4 ∧ (N C y \ (u ∪ v)).card = 2 ∧
    (∀ z ∈ N C y \ (u ∪ v), loss C z = 1 ∧ 2 ≤ corr C y z) := by
  obtain ⟨_,lo,_,_,dj⟩ := splitLow o a.hu a.hv a.d
  have rev : Duo C v u := by
    refine ⟨a.hv,a.hu,?_⟩
    simpa [D,cap,dot,eq_comm,inter_comm] using a.d
  have yv := disjoint_left.mp dj yu
  have au := dn o hy a
  have av := dn o hy rev
  rw [if_neg yv] at au
  rw [if_pos yu] at av
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have h := ncard o hy univ
    rw [inter_univ,E2_sum o.h y,hy] at h
    have q := card_sdiff_add_card_inter (N C y) (u ∪ v)
    rw [inter_union_distrib_left, card_union_of_disjoint (dj.mono inter_subset_right inter_subset_right)] at q
    omega
  intro z hz
  obtain ⟨zn,ne⟩ := mem_sdiff.mp hz
  have zx : z ≠ x := by
    rintro rfl
    have e := incident o.h y z o.hx
    have h := (mem_filter.mp zn).2
    have n : y ≠ z := by intro f; rw [f,o.hx] at hy; omega
    simp [edge,E2,n] at e h
    omega
  have lz : loss C z = 1 := by
    rcases (lows o).2.1 z zx with h|h
    · exact h
    exact (ne (lo (by simp [low,h]))).elim
  refine ⟨lz,?_⟩
  obtain ⟨card,one⟩ := neigh o hy lz zn
  have nz := dn o lz rev
  rw [if_neg (fun h => ne (mem_union_left _ h))] at nz
  by_contra! lt
  have em : (N C y \ N C z).card = 0 := by omega
  have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp em)
  have le := card_le_card (inter_subset_inter sub (Subset.refl v))
  omega
end K8
#print axioms K8.outs
