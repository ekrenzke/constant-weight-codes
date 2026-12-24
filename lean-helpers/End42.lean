import Energy42
namespace ExtendPlane
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {C : Finset (Finset α)}

omit [Fintype α] in
lemma risk_on (A : Finset α) : ∑ i ∈ A, risk C i = ∑ B ∈ C, (#(A ∩ B) : ℤ) * miss C B := by
  unfold risk
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [← filter_mem_eq_inter,count,sum_mul]
  simp only [ite_mul,one_mul,zero_mul]

lemma risk_square (h : Pack C) : ∑ i, risk C i * risk C i ≤ energy C * energy C + 6 * e2 C := by
  have t (A) (ha : A ∈ C) : ∑ i ∈ A, risk C i ≤ energy C + 6 * miss C A := by
    have s (B) (hb : B ∈ C) : (#(A ∩ B) : ℤ) * miss C B ≤
        miss C B + if A = B then 6 * miss C A else 0 := by
      by_cases ne : A = B
      · subst B; rw [inter_self,h.w A ha,ite_eq_left rfl]; omega
      rw [ite_eq_right ne,add_zero]
      exact mul_le_of_le_one_left (miss_pos B) (by exact_mod_cast h.p A ha B hb ne)
    have u := sum_le_sum s
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left ha] at u
    rw [risk_on]; exact u
  have g := sum_le_sum (s:=C) (fun A ha => mul_le_mul_of_nonneg_right (t A ha) (miss_pos (C:=C) A))
  simp only [add_mul, mul_assoc] at g
  rw [sum_add_distrib,← mul_sum,← mul_sum] at g
  unfold risk
  rw [incidence]
  exact g

lemma risk_clean (hn : Fintype.card α = 43) (h : Pack C) {i}
    (hi : defect C i = 1) (hw : deg (fresh C) i = 1) : risk C i = 0 := by
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < #{A ∈ fresh C | i ∈ A} by unfold deg at hw; omega)
  obtain ⟨ha,ia⟩ := mem_filter.mp ha
  obtain ⟨w,m⟩ := fresh_info hn h ha
  have d : deg C i = 6 := by unfold defect at hi; omega
  have t := cover_sum h i A
  have e (X) (hx : X ∈ link C i) : (#(A ∩ X) : ℤ) = 1 := by
    rw [inter_comm,m _ (mem_filter.mp hx).1]; simp
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,show (#(link C i) : ℤ) = deg C i from rfl,w,d,ite_eq_left ia] at t
  have sub : A = A ∩ extra C i := eq_of_subset_of_card_le inter_subset_left (by omega) |>.symm
  have s := extra_size hn h i
  have eq : A = extra C i := eq_of_subset_of_card_le (sub ▸ inter_subset_right) (by omega)
  rw [← lost_sum]
  apply sum_eq_zero
  intro B hb
  have l := lost_eq h hi hb
  rw [← eq, m B hb] at l
  omega

lemma point_lb (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33)
    (o : α) (ho : ∀ A ∈ C, o ∉ A) (he : energy C = 6) (i : α) :
    4 * unpaid C i + 4 * (risk C i * deg (fresh C) i) - 4 * deg (fresh C) i +
      4 * (paid C o i * deg (fresh C) i) + (if i = o then 4 * deg (fresh C) o else 0) ≤
      risk C i * risk C i := by
  have sq := mul_self_nonneg (risk C i)
  by_cases eq : i = o
  · subst i
    have r : risk C o = 0 := sum_eq_zero fun A ha => ite_eq_right (ho A ha)
    simp [paid,unpaid,empty_deg o ho,r]
  have := fresh_unique hn h o ho eq
  have g : 0 ≤ deg (fresh C) i := by unfold deg; positivity
  have u := unpaid_risk hn h hc o ho he.le i
  have d := ge_one hn h o ho i
  unfold paid unpaid at *
  rw [ite_eq_right eq,ite_eq_right eq]
  rcases show deg (fresh C) i = 0 ∨ deg (fresh C) i = 1 by omega with f|f
  · by_cases hd : defect C i = 1 <;> simp [f,hd] at u ⊢ <;> nlinarith
  · by_cases hd : defect C i = 1
    · rw [risk_clean hn h hd f,f,hd]; norm_num
    rw [f,ite_eq_right (fun hh => hd hh.1)]
    have : 2 ≤ defect C i := by omega
    nlinarith [sq_nonneg (risk C i - 2)]

lemma start42 (hn : Fintype.card α = 43) (o : α) (h : Pack C) (hc : #C = 33)
    (ho : ∀ A ∈ C, o ∉ A) : False := by
  obtain ⟨he,h2,hw,hu⟩ := energy_bound hn h hc o ho
  have g : deg (fresh C) o = 4 := by
    unfold deg
    rw [filter_true_of_mem (fun _ ha => fresh_o o ho ha),hw]; norm_num
  have t : ∑ i, deg (fresh C) i = 28 := by
    have d := degrees (C:=fresh C) (fun _ => 1)
    have c (A) (ha : A ∈ fresh C) : (#A : ℤ) = 7 := by exact_mod_cast (fresh_info hn h ha).1
    simp only [sum_const,nsmul_eq_mul,mul_one,one_mul,sum_congr rfl c,hw] at d
    omega
  have s : ∑ i, risk C i * deg (fresh C) i = 24 := by
    have c (A) (ha : A ∈ fresh C) : ∑ i ∈ A, risk C i = 6 := by
      rw [risk_on,← he]
      apply sum_congr rfl
      intro B hb
      rw [inter_comm,(fresh_info hn h ha).2 B hb]; simp
    rw [degrees,sum_congr rfl c,sum_const,nsmul_eq_mul,hw]; norm_num
  have f := sum_le_sum (s:=univ) (fun i _ => point_lb hn h hc o ho he i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hu,t,s,paid_sum hn h hc o ho,
    hw,sum_ite_eq',mem_univ,ite_true,g] at f
  have r := risk_square h
  rw [he,h2] at r
  omega

end ExtendPlane
