import Inter29
import P29
import Split29
open Finset CWBounds
namespace K8
set_option maxHeartbeats 800000

private theorem revDuo {C : Fam} {u v : Word} (a : Duo C u v) : Duo C v u := by
  refine ⟨a.hv, a.hu, ?_⟩
  simpa [D, cap, dot, eq_comm (a := u) (b := v), inter_comm u v] using a.d

private theorem score {C : Fam} {x : P} (o : One C x) {u v : Word} (a : Duo C u v) :
    ∑ y ∈ u, L C y = 20 := by
  obtain ⟨_, _, h, _, _⟩ := splitLow o a.hu a.hv a.d
  have term (z : P) (hz : z ∈ low C) :
      ∑ y ∈ u, E2 C y z = (if z ∈ v then (2:ℤ) else 0) + 4 := by
    have l : loss C z = 2 := (mem_filter.mp hz).2
    rw [sum_congr rfl (fun y _ => E2_sym C y z), AE2 o.h a.hu, l]
    by_cases e : z ∈ v
    · rw [sum_eq_single_of_mem v (show v ∈ star C z from mem_filter.mpr ⟨a.hv,e⟩)
        (fun w hw ne => h w (mem_filter.mp hw).1 ne), a.d, ite_eq_left e]
      norm_num
    · rw [sum_eq_zero (s := star C z) (fun w hw => h w (mem_filter.mp hw).1 (by
        intro eq; subst w; exact e (mem_filter.mp hw).2)), ite_eq_right e]
      norm_num
  unfold L
  rw [sum_comm, sum_congr rfl term, sum_add_distrib, ← sum_filter]
  have f : (low C).filter (fun z => z ∈ v) = v ∩ low C := by ext; simp [and_comm]
  rw [f, sum_const, sum_const, (lows o).1, (splitLow o a.hv a.hu (revDuo a).d).1]
  norm_num

private theorem scoreLow {C : Fam} {x : P} (o : One C x) {u v s t : Word}
    (a : Duo C u v) (b : Duo C s t) (su : s ≠ u) (sv : s ≠ v)
    (bound : ∀ y ∈ u, loss C y = 1 → L C y ≤ 2)
    (neg : ∀ y ∈ u, y ∈ s ∪ t → loss C y = 1 → L C y < 1) :
    12 ≤ ∑ y ∈ u ∩ low C, L C y := by
  obtain ⟨_, _, z, xu, _⟩ := splitLow o a.hu a.hv a.d
  obtain ⟨_, _, zs, _, dst⟩ := splitLow o b.hu b.hv b.d
  have tu : t ≠ u := by
    intro eq; subst t
    have h := (revDuo b).d
    rw [z s b.hu sv] at h; omega
  have tv : t ≠ v := by
    intro eq; subst t
    have h := (revDuo b).d
    rw [(splitLow o a.hv a.hu (revDuo a).d).2.2.1 s b.hu su] at h; omega
  have us : (u ∩ s).card = 2 := by
    have h := z s b.hu sv
    simp only [D, cap, Ne.symm su, ↓reduceIte, dot] at h; omega
  have ut : (u ∩ t).card = 2 := by
    have h := z t b.hv tv
    simp only [D, cap, Ne.symm tu, ↓reduceIte, dot] at h; omega
  have rem : (u \ (s ∪ t)).card = 4 := by
    have h := card_sdiff_add_card_inter u (s ∪ t)
    have d : Disjoint (u ∩ s) (u ∩ t) := dst.mono inter_subset_right inter_subset_right
    rw [inter_union_distrib_left, card_union_of_disjoint d, us, ut, o.h.1 u a.hu] at h
    omega
  let r := u \ (u ∩ low C)
  have bd : ∑ y ∈ r, L C y ≤ ∑ y ∈ r, if y ∈ s ∪ t then (0:ℤ) else 2 := by
    apply sum_le_sum
    intro y hy
    obtain ⟨yu,yn⟩ := mem_sdiff.mp hy
    have reg : loss C y = 1 := by
      rcases (lows o).2.1 y (by intro e; subst y; contradiction) with l|l
      · exact l
      · exact False.elim (yn (mem_inter.mpr ⟨yu,mem_filter.mpr ⟨mem_univ _, l⟩⟩))
    split_ifs with e
    · have := neg y yu e reg; omega
    · exact bound y yu reg
  have sub : r.filter (fun y => y ∉ s ∪ t) ⊆ u \ (s ∪ t) := by
    intro y hy
    obtain ⟨yr,yn⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp yr).1, yn⟩
  have cnt := card_le_card sub
  rw [rem] at cnt
  have eqi (y : P) : (if y ∈ s ∪ t then (0:ℤ) else 2) = (if y ∉ s ∪ t then 2 else 0) := by by_cases hy : y ∈ s ∪ t <;> simp [hy]
  simp_rw [eqi] at bd
  rw [← sum_filter, sum_const, nsmul_eq_mul] at bd
  have e := sum_sdiff (f := L C) (show u ∩ low C ⊆ u from inter_subset_left)
  rw [score o a] at e
  change ∑ y ∈ r, L C y + _ = _ at e
  omega

theorem pick {C : Fam} {x : P} (o : One C x) {u v s t : Word} (a : Duo C u v) (b : Duo C s t)
    (su : s ≠ u) (sv : s ≠ v)
    (bound : ∀ u v, Duo C u v → ∀ y ∈ u, loss C y = 1 → L C y ≤ 2) :
    ∃ y ∈ u ∪ v, y ∈ s ∪ t ∧ loss C y = 1 ∧ 1 ≤ L C y := by
  by_contra! neg
  have h := scoreLow o a b su sv (bound u v a) (fun y hy => neg y (mem_union_left _ hy))
  have k := scoreLow o (revDuo a) b sv su (bound v u (revDuo a))
    (fun y hy => neg y (mem_union_right _ hy))
  obtain ⟨_,sub,_,_,d⟩ := splitLow o a.hu a.hv a.d
  have e : u ∩ low C ∪ v ∩ low C = low C := by
    ext y
    simp only [mem_union, mem_inter]
    have m : y ∈ low C → y ∈ u ∨ y ∈ v := fun hy => mem_union.mp (sub hy)
    tauto
  have total := lbound o
  have f := sum_union (f := L C) (show Disjoint (u ∩ low C) (v ∩ low C) from
    d.mono inter_subset_left inter_subset_left)
  rw [e] at f
  omega
end K8
