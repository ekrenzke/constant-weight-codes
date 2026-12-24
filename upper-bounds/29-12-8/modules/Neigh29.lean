import Inter29
open Finset CWBounds
namespace K8
namespace NH
variable {C : Fam} {x y z : P}

theorem ic (o : One C x) (hy : loss C y = 1) (hz : loss C z = 1) (i : P) :
    inc (N C y \ N C z) i = E2 C y i - E2 C y i * E2 C z i := by
  rcases (reg o.h hy).1 i with b | b <;>
    rcases (reg o.h hz).1 i with c | c <;> simp [inc,N,b,c]

theorem diff (o : One C x) (hy : loss C y = 1) (hz : loss C z = 1) (a : z ∈ N C y) :
    ((N C y \ N C z).card : ℤ) = corr C y z := by
  have h := sum_congr (s₁:=univ) rfl (fun i _ => ic o hy hz i)
  rw [sum_sub_distrib, E2_sum o.h,gram2 o.h,hy,hz,(mem_filter.mp a).2] at h
  unfold inc at h; simpa [corr,-mem_sdiff] using h

theorem two (o : One C x) (hy : loss C y = 1) {u : Word} (hu : u ∈ star C x) :
    ∑ i ∈ u, E2 C y i = 2 := by
  rw [ae o.h (mem_filter.mp hu).1,hy,sum_eq_zero]
  · norm_num
  intro v hv
  by_cases e : u = v
  · subst v; simp [D,cap,dot,o.h.1 u (mem_filter.mp hu).1]
  · simp [D,cap,dot,e,exact_full o.h o.hx hu (mem_filter.mp hv).1 e]

theorem off (o : One C x) (hy : loss C y = 1) {i : P} (h : N C y \ N C z = {i}) : x ≠ i := by
  rintro rfl
  have e : x ≠ y := by rintro rfl; have := o.hx; omega
  have b : x ∈ N C y := (mem_sdiff.mp (show x ∈ N C y \ N C z by simp [h])).1
  have f := (mem_filter.mp b).2
  rw [E2_sym,E2,joint o.h o.hx,ite_eq_right e,ite_eq_right e] at f; norm_num at f
end NH

theorem neigh {C : Fam} {x y z : P} (o : One C x) (hy : loss C y = 1) (hz : loss C z = 1)
    (a : z ∈ N C y) : ((N C y \ N C z).card : ℤ) = corr C y z ∧ corr C y z ≠ 1 := by
  refine ⟨NH.diff o hy hz a, ?_⟩
  intro one
  have b : y ∈ N C z := mem_filter.mpr ⟨mem_univ _, (E2_sym C z y).trans (mem_filter.mp a).2⟩
  have c : corr C z y = 1 := by
    unfold corr at one ⊢; rw [sum_comm]; simpa [D,cap,dot,inter_comm,eq_comm] using one
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (N C y \ N C z).card = 1 by have := NH.diff o hy hz a; omega)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (N C z \ N C y).card = 1 by have := NH.diff o hz hy b; omega)
  have xi := NH.off o hy hi
  have ij : i ≠ j := by
    rintro rfl
    exact (mem_sdiff.mp (show i ∈ N C y \ N C z by simp [hi])).2
      (mem_sdiff.mp (show i ∈ N C z \ N C y by simp [hj])).1
  have same {u : Word} (hu : u ∈ star C x) (iu : i ∈ u) : j ∈ u := by
    have eq : ∑ t ∈ u, inc (N C y \ N C z) t = ∑ t ∈ u, inc (N C z \ N C y) t := by
      simp only [NH.ic o hy hz,NH.ic o hz hy,sum_sub_distrib,NH.two o hy hu,NH.two o hz hu,mul_comm]
    by_contra ju
    simp [hi,hj,inc,iu,ju] at eq
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp (joint_card o.h o.hx xi)
  obtain ⟨hu,iu⟩ := mem_filter.mp (show u ∈ star (star C x) i by simp [eq])
  obtain ⟨hv,iv⟩ := mem_filter.mp (show v ∈ star (star C x) i by simp [eq])
  have xj := NH.off o hz hj
  have sub : ({x,i,j} : Word) ⊆ u ∩ v := by
    simp [insert_subset_iff,(mem_filter.mp hu).2,(mem_filter.mp hv).2,iu,iv,same hu iu,same hv iv]
  have l := card_le_card sub
  simp [xi,xj,ij,exact_full o.h o.hx hu (mem_filter.mp hv).1 uv] at l
end K8
#print axioms K8.neigh
