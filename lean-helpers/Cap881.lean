import Plane43
namespace Cap31
open Finset ExtendPlane

theorem noEight {C : Finset (Finset (Fin 43))}
    {V : Finset (Fin 43)} (hc : Pack C) (hv : #V = 8) (full : ∀ i ∈ V, deg C i = 7)
    (cap : ∀ A ∈ C, #(A ∩ V) ≤ 2) : False := by
  have hn : Fintype.card (Fin 43) = 43 := by simp
  have d (i) (hi : i ∈ V) : defect C i = 0 := by simp [defect,full _ hi]
  let H := {A ∈ C | #(V ∩ A) = 2}
  have sub : H ⊆ C := filter_subset _ _
  have hh : Pack H := ⟨fun _ ha => hc.w _ (sub ha),
    fun _ ha _ hb ne => hc.p _ (sub ha) _ (sub hb) ne⟩
  refine impossible (H:=H) (V:=V) ⟨hh, ?_, hv, fun _ ha => (mem_filter.mp ha).2, ?_⟩
  · intro A ha B hb ne
    apply core_hit hc (sub ha) _ ne
    refine mem_filter.mpr ⟨sub hb, ?_⟩
    have e : #(V ∩ B) = 2 := (mem_filter.mp hb).2
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #(V ∩ B) by omega)
    obtain ⟨vi,bi⟩ := mem_inter.mp hi
    by_contra h
    have := (low hn hc (A:=B) (mem_filter.mpr ⟨sub hb,h⟩) bi).1
    rw [d i vi] at this
    omega
  · intro i hi
    have cov := cover_sum hc i V
    rw [singleton_extra hn hc (d _ hi), if_pos hi, full _ hi, hv, inter_singleton_of_mem hi] at cov
    have lc : (#(link C i) : ℤ) = 7 := full _ hi
    have e : ∑ B ∈ link C i, ((2 : ℤ) - #(V ∩ B)) = 0 := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,lc]
      simp at cov
      omega
    have eq : link H i = link C i := by
      apply Subset.antisymm
      · intro B hb
        exact mem_filter.mpr ⟨sub (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
      intro B hb
      have ge (A) (ha : A ∈ link C i) : 0 ≤ (2 : ℤ) - #(V ∩ A) := by
        rw [inter_comm];have := cap _ (mem_filter.mp ha).1;omega
      have t := single_le_sum ge hb
      rw [e] at t
      have := ge B hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hb).1,by omega⟩,(mem_filter.mp hb).2⟩
    apply singleton_extra hn hh
    change 7 - (#(link H i) : ℤ) = 0
    rw [eq,lc];norm_num
#print axioms noEight
end Cap31
