import Eight37

namespace Cap37.State
open ExtendPlane Finset
variable (P : State)

theorem unit37 {A} (ha : A ∈ rogue P.C) : ∃ i ∈ A, i ∈ P.U := by
  by_contra! h
  apply P.eight (mem_filter.mp ha).1
  intro i hi
  have := (low (Fintype.card_fin _) P.pack ha hi).1
  have n : defect P.C i ≠ 1 := fun e => h i hi (mem_filter.mpr ⟨mem_univ _, e⟩)
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

theorem someGap37 (g : P.Good) {i} (hi : i ∈ P.U) {A} (ha : A ∈ P.C)
    (l : 0 < lost P.C i A) : ∃ j ∈ A ∩ extra P.C i, j ∉ P.U := by
  by_contra! h
  have c : #(A ∩ extra P.C i) ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    have t := g i hi x (mem_inter.mpr ⟨(mem_inter.mp hx).2,h x hx⟩)
      y (mem_inter.mpr ⟨(mem_inter.mp hy).2,h y hy⟩)
    by_contra ne
    exact (pair_iff x y).mp ((mem_filter.mp t).2.resolve_left (Ne.symm ne))
      A ha (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have := lost_eq P.pack (mem_filter.mp hi).2 ha
  omega

theorem risk37 (g : P.Good) {i} (hi : i ∈ P.U) : risk P.C i ≤ 4 := by
  by_contra! r
  obtain ⟨A, ha, l⟩ : ∃ A ∈ P.C, 0 < lost P.C i A := by
    by_contra! b
    have e := sum_nonpos b
    rw [lost_sum] at e
    omega
  obtain ⟨j,hj,nj⟩ := P.someGap37 g hi ha l
  have hn : Fintype.card Pt = 43 := Fintype.card_fin _
  have di : defect P.C i = 1 := (mem_filter.mp hi).2
  have pos (x) (hx : x ∈ extra P.C i) : 1 ≤ defect P.C x := by
    have := regular hn P.pack x
    by_contra! b
    have t := (ExtendPlane.symm i x).mp hx
    rw [singleton_extra hn P.pack (by omega), mem_singleton] at t
    subst x; omega
  have b := single_le_sum (f:=fun x => defect P.C x - 1)
    (fun x hx => sub_nonneg.mpr (pos x hx)) (mem_inter.mp hj).2
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at b
  have e := risk_eq hn P.pack i
  rw [di, one_mul, P.size] at e
  have := extra_size hn P.pack i
  have := pos j (mem_inter.mp hj).2
  apply nj
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold defect at di
  omega

theorem weak37 (g : P.Good) {A} (ha : A ∈ rogue P.C) :
    2 ≤ miss P.C A ∧ miss P.C A ≤ 4 := by
  have a := (mem_filter.mp ha).1
  constructor
  · obtain ⟨B,hb,d⟩ := opposite P.pack ha
    obtain ⟨i,ib,hi⟩ := P.unit37 hb
    have l : 0 < lost P.C i A := by
      have b : B ∈ link P.C i := mem_filter.mpr ⟨(mem_filter.mp hb).1,ib⟩
      have t := single_le_sum (f:=fun X => if #(X ∩ A) = 0 then (1 : ℤ) else 0)
        (fun _ _ => by split <;> norm_num) b
      rw [disjoint_iff_inter_eq_empty.mp d.symm, card_empty, ite_eq_left rfl] at t
      exact lt_of_lt_of_le (by decide : (0:ℤ) < 1) t
    obtain ⟨j,hj,nj⟩ := P.someGap37 g hi a l
    have pos (x) (hx : x ∈ A) := (low (Fintype.card_fin _) P.pack ha hx).1
    have t := single_le_sum (f:=fun x => defect P.C x - 1)
      (fun x hx => sub_nonneg.mpr (pos x hx)) (mem_inter.mp hj).1
    rw [sum_sub_distrib, line P.pack a, P.size, sum_const, nsmul_eq_mul, P.pack.w _ a] at t
    have := pos j (mem_inter.mp hj).1
    have : defect P.C j ≠ 1 := fun e => nj (mem_filter.mpr ⟨mem_univ _,e⟩)
    omega
  · obtain ⟨i,ia,hi⟩ := P.unit37 ha
    exact (risk_ge i a ia).trans (P.risk37 g hi)

end Cap37.State
