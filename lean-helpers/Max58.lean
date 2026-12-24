import Stats58
open Finset Matrix
namespace P58.Design
variable (P : Design)

theorem max_not_gap (i : Pt) : i ∉ P.gap i := by simp [gap]

theorem max_d_zero (i : Pt) (hi : i ∈ P.high) : P.d i = 0 := by
  simpa [high, low] using hi

theorem max_sum_split (i : Pt) (x : Pt → ℚ) :
    (∑ j ∈ P.gap i ∩ P.low, x j) + (∑ j ∈ P.gap i ∩ P.high, x j) = ∑ j ∈ P.gap i, x j := by
  rw [show P.gap i ∩ P.high = P.gap i \ P.low by ext; simp [high]]
  exact sum_inter_add_sum_sdiff ..

theorem max_card_split (i : Pt) :
    (P.gap i ∩ P.low).card + (P.gap i ∩ P.high).card = 2 + 7 * P.d i := by
  rw [show P.gap i ∩ P.high = P.gap i \ P.low by ext; simp [high], add_comm,
    card_sdiff_add_card_inter, P.card_gap]

theorem max_kernel (hd : P.M.det = 0) :
    ∃ (x : Pt → ℚ) (i : Pt), i ∈ P.low ∧ x i = 1 ∧ (∀ i, |x i| ≤ 1) ∧
    (∀ h ∈ P.high, x h ≤ 2/7) ∧ (∀ h ∈ P.high, 7*x h = ∑ j ∈ P.gap h, x j) ∧
    ∀ i, (7 - (P.d i : ℚ))*x i + P.d i/6 * (∑ j ∈ P.low, P.d j*x j) = ∑ j ∈ P.gap i, x j := by
  obtain ⟨v,hv,hk⟩ := exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun i => |v i|) univ_nonempty
  have hn : v a ≠ 0 := by
    intro h
    apply hv
    funext i
    simpa [h] using ha i (mem_univ i)
  let x := (v a)⁻¹ • v
  have hx : P.M *ᵥ x = 0 := by rw [show x = _ from rfl, mulVec_smul, hk, smul_zero]
  have ha' : x a = 1 := by simp [x, hn]
  have ub (i) : |x i| ≤ 1 := by
    change |(v a)⁻¹ * v i| ≤ 1
    rw [mul_comm, ← div_eq_mul_inv, abs_div]
    exact (div_le_one (abs_pos.mpr hn)).mpr (ha i (mem_univ _))
  have eq (i) : (7 - (P.d i : ℚ))*x i + P.d i/6 * (∑ j ∈ P.low, P.d j*x j) = ∑ j ∈ P.gap i, x j := by
    have hz : ∑ j, P.M i j*x j = 0 := congrFun hx i
    have e (j) : P.M i j*x j = (if i = j then (7 - (P.d i : ℚ))*x j else 0) -
        (if j ∈ P.gap i then x j else 0) + (P.d i : ℚ)/6 * (if 0 < P.d j then P.d j*x j else 0) := by
      by_cases h : i = j
      · subst j; simp [M, P.max_not_gap]; split <;> first | ring1 | (have : P.d i = 0 := (by omega); simp [this])
      simp [M, h]
      by_cases hy : 0 < P.d j
      · simp only [hy, ite_true]; split <;> ring
      · have : P.d j = 0 := by omega
        simp [this]; split <;> ring
    simp_rw [e] at hz
    rw [sum_add_distrib, sum_sub_distrib, Fintype.sum_ite_eq, ← sum_filter, ← mul_sum,
      ← sum_filter, show univ.filter (· ∈ P.gap i) = P.gap i by ext; simp] at hz
    unfold low
    linarith only [hz]
  have hi (h) (hh : h ∈ P.high) : 7*x h = ∑ j ∈ P.gap h, x j := by
    simpa [P.max_d_zero h hh] using eq h
  have hb (h) (hh : h ∈ P.high) : x h ≤ 2/7 := by
    have t := sum_le_card_nsmul (P.gap h) x 1 fun i _ => (le_abs_self _).trans (ub i)
    rw [← hi h hh, P.card_gap, P.max_d_zero h hh] at t
    norm_num at t
    linarith
  refine ⟨x,a,?_,ha',ub,hb,hi,eq⟩
  by_contra h
  have := hb a (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  linarith

theorem max_parts (i : Pt) (hi : i ∈ P.low) (x : Pt → ℚ) :
    x i + (∑ j ∈ P.gap i ∩ P.low, x j) + (∑ j ∈ P.low \ insert i (P.gap i), x j) =
      ∑ j ∈ P.low, x j := by
  have h : insert i (P.gap i ∩ P.low) ⊆ P.low := insert_subset hi inter_subset_right
  rw [← sum_insert (by simp [P.max_not_gap]), add_comm, ← sum_sdiff (f := x) h]
  congr 2
  ext j
  simp
  tauto

theorem max_counts (i : Pt) (hi : i ∈ P.low) :
    1 + (P.gap i ∩ P.low).card + (P.low \ insert i (P.gap i)).card = P.low.card := by
  have t := P.max_parts i hi (fun _ => 1)
  simp at t
  exact_mod_cast t

theorem maxEight (hm : P.low.card = 8) (hu : ∀ i ∈ P.low, P.d i = 1) (hd : P.M.det = 0) :
    ∃ x : Pt → ℚ, (∀ i, x i ≤ 1) ∧ (∀ h ∈ P.high, x h ≤ 2/7) ∧
    (∀ h ∈ P.high, 7*x h = ∑ j ∈ P.gap h, x j) ∧ 54/7 ≤ ∑ i ∈ P.low, x i ∧
    ∀ i ∈ P.low, 42*x i + 6*(∑ j ∈ P.low \ insert i (P.gap i), x j) =
      5*(∑ j ∈ P.low, x j)+6*(∑ h ∈ P.gap i ∩ P.high, x h) := by
  obtain ⟨x,a,ha,ha',ub,hb,hi,eq⟩ := P.max_kernel hd
  have le (i) := (le_abs_self _).trans (ub i)
  have ee (i) (hil : i ∈ P.low) : 42*x i + 6*(∑ j ∈ P.low \ insert i (P.gap i), x j) =
      5*(∑ j ∈ P.low, x j)+6*(∑ h ∈ P.gap i ∩ P.high, x h) := by
    have := eq i
    rw [hu i hil, sum_congr (s₁ := P.low) rfl (g := x) (fun j hj => by simp [hu j hj])] at this
    push_cast at this
    linarith only [this, P.max_parts i hil x, P.max_sum_split i x]
  refine ⟨x,le,hb,hi,?_,ee⟩
  have e := ee a ha
  have k := P.max_counts a ha
  rw [hm] at k
  have s := P.max_card_split a
  rw [hu a ha] at s
  have b := sum_le_card_nsmul (P.gap a ∩ P.high) x (2/7) fun j hj => hb j (mem_inter.mp hj).2
  have c := sum_le_card_nsmul (P.gap a ∩ P.low) x 1 fun j _ => le j
  let F := P.low \ insert a (P.gap a)
  have d : ∑ j ∈ F, (-1 : ℚ) ≤ ∑ j ∈ F, x j := sum_le_sum fun j _ => (abs_le.mp (ub j)).1
  rw [sum_const] at d
  simp only [nsmul_eq_mul] at b c d
  have z := P.max_parts a ha x
  have f : F.card = 0 := by
    by_contra hn
    have h : 1 ≤ F.card := by omega
    unfold F at *
    qify at h k s
    linarith only [h,k,s,z,e,d,c,b,ha']
  have hf : P.low \ insert a (P.gap a) = ∅ := card_eq_zero.mp f
  rw [hf,sum_empty] at e
  unfold F at f
  qify at k s f
  linarith only [k,s,f,e,b,ha']

#print axioms maxEight
end P58.Design
