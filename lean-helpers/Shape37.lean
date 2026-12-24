import NoFour37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

theorem once37 (g : P.Good) (hv : 4 ≤ #P.V) {A} (ha : A ∈ rogue P.C) {i} (hi : i ∈ A ∩ P.U) :
    deg (rogue P.C) i = 1 := by
  have upper := P.noFour37 g hv (mem_inter.mp hi).2
  have lower := (low (by rfl) P.pack ha (mem_inter.mp hi).1).2
  have di : defect P.C i = 1 := (mem_filter.mp (mem_inter.mp hi).2).2
  rw [split_defect,di] at lower
  have b : 2 * deg (rogue P.C) i ≤ risk P.C i := by
    rw [deg,count,rogue,sum_filter,mul_sum,risk]
    apply sum_le_sum
    intro B hb
    by_cases h : miss P.C B ≠ 0
    · have := (P.weak37 g (mem_filter.mpr ⟨hb,h⟩)).1
      split_ifs <;> omega
    simp [not_ne_iff.mp h]
  omega

theorem shape37 (g : P.Good) (hv : 4 ≤ #P.V) {A} (ha : A ∈ rogue P.C) :
    miss P.C A = 3 ∧ #(A ∩ P.W) = 2 ∧ (∀ i ∈ A ∩ P.W, defect P.C i = 2) := by
  have hc := (mem_filter.mp ha).1
  have wd := P.pack.w _ hc
  have h2 : 2 ≤ #(A ∩ P.W) := by
    have d := P.heavy37 hv ha
    have sub : heavy P.C A ⊆ A ∩ P.W := by
      intro i hi
      obtain ⟨ai,p⟩ := mem_filter.mp hi
      refine mem_inter.mpr ⟨ai,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      have lo := (low (by rfl) P.pack ha ai).1
      by_contra! z
      have d := P.once37 g hv ha (i:=i) (mem_inter.mpr ⟨ai,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
      rw [split_defect,d] at p; omega
    have t := d.trans (sum_le_sum (fun i hi => P.p37 hv (low (by rfl) P.pack ha (mem_filter.mp hi).1).1))
    rw [sum_const,nsmul_eq_mul] at t
    have := card_le_card sub
    omega
  obtain ⟨i,ai,n⟩ : ∃ i ∈ A, i ∉ P.W := by by_contra! q; exact P.eight hc q
  have u : i ∈ P.U := by
    have t := (low (by rfl) P.pack ha ai).1
    simp [W] at n; simp [U];omega
  have b := (risk_ge i hc ai).trans (P.noFour37 g hv u)
  have bd (j) (hj : j ∈ A) : 1 + (if j ∈ P.W then 1 else (0 : ℤ)) ≤ defect P.C j := by
    have := (low (by rfl) P.pack ha hj).1
    simp only [W,mem_filter,mem_univ,true_and]; split <;> omega
  have t := sum_le_sum bd
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,wd,←count,filter_mem_eq_inter,line P.pack hc,P.size] at t
  refine ⟨by omega,by omega,?_⟩
  have eq := (sum_eq_sum_iff_of_le bd).mp (by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,wd,←count,filter_mem_eq_inter,line P.pack hc,P.size];omega)
  intro j hj
  have d := eq j (mem_inter.mp hj).1
  rw [ite_eq_left (mem_inter.mp hj).2] at d;omega

end Cap37.State
#print axioms Cap37.State.shape37
