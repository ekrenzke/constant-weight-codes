import Fresh42
namespace ExtendPlane
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {C : Finset (Finset α)}

def surplus (C : Finset (Finset α)) (o i : α) : ℤ := if i = o then 0 else max 0 (defect C i - 2)
def mass (C : Finset (Finset α)) (o : α) := ∑ i, surplus C o i

omit [Fintype α] in
lemma surplus_pos (o i : α) : 0 ≤ surplus C o i := by unfold surplus; split <;> omega

lemma mass_bound (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33)
    (o : α) (ho : ∀ A ∈ C, o ∉ A) : 2 * mass C o + energy C ≤ 6 := by
  have t (i : α) (_ : i ∈ (univ : Finset α)) :
      2 * surplus C o i + (if i = o then 30 else 0) ≤ defect C i * (defect C i - 2) - defect C i + 2 := by
    by_cases he : i = o
    · subst i; simp [surplus, empty_deg o ho]
    have hd := ge_one hn h o ho i
    simp only [surplus,ite_eq_right he]
    rcases show defect C i = 1 ∨ defect C i = 2 ∨ 3 ≤ defect C i by omega with e|e|e
    · norm_num [e]
    · norm_num [e]
    rw [max_eq_right (by omega)]
    nlinarith
  have s := sum_le_sum t
  rw [sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left (mem_univ o),sum_add_distrib,sum_sub_distrib,
    total hn h,hc,sum_const,nsmul_eq_mul,card_univ,hn] at s
  have m := moments hn h
  rw [hc] at m
  unfold mass energy; omega

lemma weighted_unpaid (h : Pack C) (hc : #C = 33) (o : α) (ho : ∀ A ∈ C, o ∉ A)
    {A} (ha : A ∈ C) : (∑ i ∈ A, unpaid C i) + miss C A ≤ 4 + mass C o := by
  have t (i) (hi : i ∈ A) : unpaid C i ≤ 2 - defect C i + surplus C o i := by
    have e : i ≠ o := fun eq => ho A ha (eq ▸ hi)
    simp only [surplus,ite_eq_right e,unpaid]; split <;> omega
  have s := sum_le_sum t
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,h.w A ha,line h ha,hc] at s
  have r : ∑ i ∈ A, surplus C o i ≤ mass C o := sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ => surplus_pos o i)
  omega

omit [Fintype α] in
lemma miss_pos (A : Finset α) : 0 ≤ miss C A := by unfold miss; positivity

def e2 (C : Finset (Finset α)) := ∑ A ∈ C, miss C A * miss C A

lemma energy_bound (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33)
    (o : α) (ho : ∀ A ∈ C, o ∉ A) :
    energy C = 6 ∧ e2 C = 6 ∧ #(fresh C) = 4 ∧ ∑ i, unpaid C i = 9 := by
  have a : 0 ≤ mass C o := sum_nonneg fun i _ => surplus_pos o i
  have b := mass_bound hn h hc o ho
  have c := unpaid_sum hn h hc o ho
  have d := fresh_count hn h hc
  have e : energy C ≤ e2 C := by
    apply sum_le_sum
    intro A _
    rcases show miss C A ≤ 0 ∨ 1 ≤ miss C A by omega with e|e <;> nlinarith
  have f := sum_le_sum (s:=univ) (fun i _ => unpaid_risk hn h hc o ho (by omega) i)
  unfold risk at f
  rw [← mul_sum,incidence] at f
  have g := sum_le_sum (s:=C) (fun A ha =>
    mul_le_mul_of_nonneg_right (weighted_unpaid h hc o ho ha) (miss_pos (C:=C) A))
  simp_rw [add_mul (∑ i ∈ _, unpaid C i)] at g
  rw [sum_add_distrib,← mul_sum] at g
  change _ + e2 C ≤ (4 + mass C o) * energy C at g
  have h1 : 18 ≤ (3 + mass C o) * energy C := by linarith
  have h2 := mul_le_mul_of_nonneg_left b (show 0 ≤ 3 + mass C o by omega)
  have h3 : mass C o = 0 := by nlinarith
  rw [h3] at h1 g
  omega
