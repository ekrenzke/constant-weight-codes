import Dis32
namespace Cap32.State
open ExtendPlane Finset
variable (P : State)

private theorem sixSp (S : Line) :
    0 ≤ ∑ i ∈ S, surplus P.C P.o i ∧ ∑ i ∈ S, surplus P.C P.o i ≤ P.sp :=
  ⟨sum_nonneg fun _ _ => surplus_pos _ _,
   sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => surplus_pos _ _⟩

private theorem sixPos (i : Pt) : 0 ≤ risk P.C i := by
  rw [risk, ← sum_filter]
  exact sum_nonneg fun _ _ => miss_pos _

private theorem sixMin (hg : 6 ≤ P.g) {i : Pt} (hr : risk P.C i ≠ 0) : 2 ≤ risk P.C i := by
  obtain ⟨A,ha,h⟩ : ∃ A ∈ P.C, (if i ∈ A then miss P.C A else 0) ≠ 0 := by
    by_contra! hn
    exact hr (sum_eq_zero hn)
  split at h
  · have := (P.nmax (mem_filter.mpr ⟨ha,h⟩)).2
    have := P.nlow ha
    have := risk_ge i ha (by assumption)
    omega
  · contradiction

private theorem sixDirty {i j : Pt} (hi : i ∈ P.H) (hr : risk P.C i ≠ 0) (hj : j ∈ P.grp i) :
    risk P.C j ≠ 0 := by
  obtain ⟨hx,hj⟩ := mem_inter.mp hj
  intro h
  have eq := P.grp_eq hi hj hx
  have he : extra P.C i = extra P.C j := by
    apply (P.sameX hi hj eq).mpr
    intro A ha B hb hd
    obtain ⟨hb,hjB⟩ := mem_filter.mp hb
    have hm := risk_ge j hb hjB
    have hn : 0 < miss P.C B := by
      rw [miss,Int.natCast_pos]
      exact card_pos.mpr ⟨A,mem_filter.mpr ⟨(mem_filter.mp ha).1,by rwa [inter_comm]⟩⟩
    omega
  have := P.Xsum hi
  rw [he] at this
  have := P.Xsum hj
  omega

-- A dirty group costs at least eight units; one point paying three would
-- increase its size to five, forcing equality in incompatible budgets.
private theorem sixCost (hg : 6 ≤ P.g) {i : Pt} (hi : i ∈ P.H) (hr : risk P.C i ≠ 0) :
    8 ≤ P.R ∧ risk P.C i ≤ 2 := by
  have h := P.riskGrp hi
  have hs := P.sixSp (extra P.C i)
  have hm := P.sixMin hg hr
  have ub : ∑ j ∈ P.grp i, risk P.C j ≤ P.R :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => P.sixPos _
  have low (k : ℤ) (hk : ∀ j ∈ P.grp i, k ≤ risk P.C j) :
      (#(P.grp i) : ℤ) * k ≤ P.R := by
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hk).trans ub
  have ht := low 2 fun j hj => P.sixMin hg (P.sixDirty hi hr hj)
  refine ⟨by omega, ?_⟩
  by_contra! big
  have bd := P.budget32
  have rh := P.Rhi.2 (by omega)
  by_cases hz : P.sp = 0
  · have := low 3 fun j hj => by
      obtain ⟨hx,hj⟩ := mem_inter.mp hj
      have eq := P.grp_eq hi hj hx
      have := P.riskGrp hj
      rw [← eq] at this
      have := P.sixSp (extra P.C j)
      omega
    omega
  have t (j) (hj : j ∈ P.grp i) : (2:ℤ) + (if j = i then 1 else 0) ≤ risk P.C j := by
    have := P.sixMin hg (P.sixDirty hi hr hj)
    split
    · subst j; omega
    · omega
  have := (sum_le_sum t).trans ub
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',ite_eq_left (P.self hi)] at this
  omega

private theorem sixExact (hz : P.sp = 0) :
    energy P.C = 12 ∧ ∀ A ∈ P.C, P.n A + miss P.C A = 3 := by
  have d (i : Pt) (hi : i ≠ P.o) : defect P.C i = 1 ∨ defect P.C i = 2 := by
    have a := (P.sixSp {i}).2
    rw [sum_singleton,surplus,ite_eq_right hi] at a
    have := P.ge i
    omega
  constructor
  · have e (i : Pt) (_ : i ∈ (univ : Finset Pt)) :
        defect P.C i * (defect P.C i - 2) =
        (if i = P.o then (35:ℤ) else 0) - if i ∈ P.H then 1 else 0 := by
      simp only [P.hd]
      by_cases he : i = P.o
      · subst i; norm_num [P.od]
      rcases d i he with h|h <;> norm_num [he,h]
    have h := moments hn P.pack
    rw [P.size,sum_congr rfl e,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ _),
      ← count,filter_mem_eq_inter,univ_inter,P.highs,hz] at h
    unfold energy; omega
  intro A ha
  have t (i) (hi : i ∈ A) : defect P.C i + (if i ∈ P.H then (1:ℤ) else 0) = 2 := by
    simp only [P.hd]
    have ne : i ≠ P.o := fun e => P.ho A ha (e ▸ hi)
    have := d i ne
    split <;> omega
  have h := sum_congr rfl t
  rw [sum_add_distrib,line P.pack ha,P.size,← count,filter_mem_eq_inter,
      sum_const,nsmul_eq_mul,P.pack.w _ ha] at h
  unfold n; omega

-- A line without high points would use at least three of the four
-- remaining units. This forces zero surplus, so its exact cost is three.
private theorem sixOne (hg : 6 ≤ P.g) (lower : 8 ≤ P.R) (evenR : 2 ∣ P.R)
    {A : Line} (ha : A ∈ rogue P.C) : P.n A = 1 := by
  have hmax := (P.nmax ha).2
  have nn : 0 ≤ P.n A := by unfold n; positivity
  by_contra hn
  have hz : P.n A = 0 := by omega
  have hlow := P.nlow (mem_filter.mp ha).1
  have eq : energy P.C - P.R = ∑ B ∈ P.C, (miss P.C B - miss P.C B * P.n B) := by
    rw [P.Rcalc,energy,sum_sub_distrib]
  have bound : miss P.C A - miss P.C A * P.n A ≤ energy P.C - P.R := by
    rw [eq]
    apply single_le_sum _ (mem_filter.mp ha).1
    intro B hb
    by_cases he : miss P.C B = 0
    · simp [he]
    have := (P.nmax (mem_filter.mpr ⟨hb,he⟩)).2
    exact sub_nonneg.mpr (mul_le_of_le_one_right (miss_pos _) (by omega))
  rw [hz,mul_zero] at bound
  have bd := P.budget32
  have sp := P.sixSp ∅
  obtain ⟨he,ht⟩ := P.sixExact (by omega)
  have hd : 3 ∣ energy P.C - P.R := by
    rw [eq]
    apply Finset.dvd_sum
    intro B hb
    by_cases hm : miss P.C B = 0
    · simp [hm]
    have := (P.nmax (mem_filter.mpr ⟨hb,hm⟩)).2
    have nnB : 0 ≤ P.n B := by unfold n; positivity
    have := ht B hb
    rcases show P.n B = 0 ∨ P.n B = 1 by omega with h|h
    · simp [h,show miss P.C B = 3 by omega]
    · simp [h]
  omega

theorem six (hg : 6 ≤ P.g) (hex : ∃ i ∈ P.H, risk P.C i ≠ 0) :
    (∀ A ∈ rogue P.C, P.n A = 1 ∧ miss P.C A = 2) ∧ (∀ i ∈ P.H, risk P.C i ≤ 2) := by
  have ub (i) (hi : i ∈ P.H) : risk P.C i ≤ 2 := by
    by_cases he : risk P.C i = 0
    · omega
    exact (P.sixCost hg hi he).2
  refine ⟨?_,ub⟩
  obtain ⟨i,hi,hr⟩ := hex
  have evenR : 2 ∣ P.R := by
    apply Finset.dvd_sum
    intro j hj
    by_cases he : risk P.C j = 0
    · simp [he]
    have := P.sixMin hg he
    have := ub j hj
    omega
  intro A ha
  have one := P.sixOne hg (P.sixCost hg hi hr).1 evenR ha
  refine ⟨one,?_⟩
  have hn := P.nlow (mem_filter.mp ha).1
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(A ∩ P.H) by unfold n at one; omega)
  obtain ⟨ja,jh⟩ := mem_inter.mp hj
  have := risk_ge j (mem_filter.mp ha).1 ja
  have := ub j jh
  omega
end Cap32.State
