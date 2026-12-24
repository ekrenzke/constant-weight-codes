import Base29
namespace P29.Design
open Finset
variable (D : Design)

def hit (S : Finset R) (b : B) := (D.x b ∩ S).card

theorem hit_sum (S : Finset R) : ∑ b, D.hit S b = 7*S.card := by
  have h b : D.hit S b = ∑ i ∈ S, if b ∈ D.X i then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    unfold hit
    congr 1
    ext i; simp [x,and_comm]
  simp_rw [h]
  rw [sum_comm]
  simp [D.reg,mul_comm]

theorem hit_dot (S T : Finset R) : ∑ b, D.hit S b * D.hit T b = S.card*T.card + 6*(S ∩ T).card := by
  have h U b : D.hit U b = ∑ i ∈ U, if b ∈ D.X i then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    unfold hit
    congr 1
    ext i; simp [x,and_comm]
  simp_rw [h, sum_mul,mul_sum]
  rw [sum_comm]
  have h1 i j : (∑ b, (if b ∈ D.X i then 1 else 0 : ℕ)*(if b ∈ D.X j then 1 else 0)) = 1 + if i=j then 6 else 0 := by
    have hh b : (if b ∈ D.X i then 1 else 0 : ℕ)*(if b ∈ D.X j then 1 else 0) = if b ∈ D.X i ∩ D.X j then 1 else 0 := by by_cases h : b ∈ D.X i <;> simp [h]
    simp_rw [hh]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,smul_eq_mul,mul_one]
    by_cases e : i = j
    · simp [e,D.reg]
    · simp [D.xx _ _ e,e]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  simp_rw [h1,sum_add_distrib]
  have h2 i : (∑ j ∈ T, if i=j then 6 else 0 : ℕ) = if i ∈ T then 6 else 0 := by simp
  simp_rw [h2]
  have e : S.filter (· ∈ T) = S ∩ T := by ext; simp
  rw [← sum_filter,e]; simp [mul_comm]

lemma hit_all (b : B) : D.hit univ b = 5 - (D.y b).card := by
  have h : (D.x b).card + (D.y b).card = 5 := D.wt b
  simp only [hit,inter_univ]; omega

lemma block_stats : (D.blocks 0).card ≤ 3 ∧ 3 ≤ (D.blocks 2).card := by
  let t b := D.hit univ b
  have hm : ∑ b, t b = 147 := by simp [t, D.hit_sum, R]
  have hn : ∑ b, t b*t b = 567 := by rw [D.hit_dot]; simp [R]
  have hh : ∑ b : B, 1 = 39 := by simp [B]
  have h b : (D.y b).card ≤ 5 := by
    have : (D.x b).card + (D.y b).card = 5 := D.wt b
    omega
  have e : ∀ m : Fin 6, let u := 5-m.val; (if m.val=0 then 2 else 0)+7*u ≤ u*u+12 ∧ 6*u ≤ (if m.val=2 then 1 else 0) + u*u+8 := by decide
  have he b := e ⟨_,Nat.lt_succ_of_le (h b)⟩
  change ∀ b, (if (D.y b).card=0 then 2 else 0)+7*(5-(D.y b).card) ≤ _ ∧ _ at he
  simp only [← D.hit_all] at he
  have ha := sum_le_sum (s := (univ : Finset B)) (fun i _ => (he i).1)
  have hb := sum_le_sum (s := (univ : Finset B)) (fun i _ => (he i).2)
  simp only [t] at hm hn
  simp only [sum_add_distrib, ← mul_sum,hm,hn,← sum_filter,sum_const,smul_eq_mul, card_univ,Fintype.card_fin,B] at ha hb
  unfold blocks B
  omega
end P29.Design
