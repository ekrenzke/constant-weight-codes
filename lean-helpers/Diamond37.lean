import Base37
namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

/-- Two defect-one points which are collinear share at most one gap neighbor. -/
theorem diamond {i j : Pt} (hi : i ∈ P.U) (hj : j ∈ P.U) (n : j ∉ extra P.C i) :
    #(extra P.C i ∩ extra P.C j) ≤ 1 := by
  have di := (mem_filter.mp hi).2
  have dj := (mem_filter.mp hj).2
  change defect P.C i = 1 at di
  change defect P.C j = 1 at dj
  have t := cover_sum P.pack j (extra P.C i)
  rw [ite_eq_right n] at t
  have s := extra_size (Fintype.card_fin 43) P.pack i
  have lb := sum_le_sum (s := link P.C j) (f:=fun _ => (1 : ℤ))
      (g:=fun B => (#(extra P.C i ∩ B) : ℤ)) (fun B h => by
        rw [inter_comm, lost_eq P.pack di (mem_filter.mp h).1]
        have := lost_pos P.C i B; omega)
  rw [sum_const,nsmul_eq_mul,show (#(link P.C j) : ℤ) = deg P.C j from rfl] at lb
  unfold defect at di dj
  omega

/-- Gap neighborhoods on U are unions of cliques away from their centers. -/
theorem diamond_trans {i x y z : Pt} (hx : x ∈ P.G i) (hz : z ∈ P.G i) (ne : i ≠ y)
    (hxy : y ∈ extra P.C x) (hzy : y ∈ extra P.C z) : z ∈ extra P.C x := by
  by_contra n
  obtain ⟨hi,hu⟩ := mem_inter.mp hx
  obtain ⟨hj,hv⟩ := mem_inter.mp hz
  apply ne
  exact card_le_one_iff.mp (P.diamond hu hv n)
    (mem_inter.mpr ⟨(ExtendPlane.symm _ _).mp hi,(ExtendPlane.symm _ _).mp hj⟩)
    (mem_inter.mpr ⟨hxy,hzy⟩)
end Cap37.State
#print axioms Cap37.State.diamond_trans
