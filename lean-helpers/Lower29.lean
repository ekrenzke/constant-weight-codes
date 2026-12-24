import Upper29
namespace P29
open Finset
open scoped Classical

def pc (v : R → K) (i j : R) : ℕ := if v i = v j then 1 else 0
def tc (v : R → K) (i j k : R) : ℕ := if v i + v j + v k = 0 then 1 else 0

lemma sum_v (v : R → K) (f : K → ℕ) :
    (∑ i, f (v i)) = ct v 0*f 0 + ct v 1*f 1 + ct v 2*f 2 := by
  simpa only [univ_inter,color,ct] using label_sum v univ f

set_option maxHeartbeats 500000 in
lemma score_eq (v : R → K) : score v =
    (∑ i, ∑ j, ∑ k, tc v i j k) + 9*(∑ i, ∑ j, pc v i j) := by
  let f (a b c : K) : ℕ := if a+b+c=0 then 1 else 0
  let g (a b : K) : ℕ := if a=b then 1 else 0
  unfold score tc pc
  rw [sum_v v (fun a => ∑ j, ∑ k, f a (v j) (v k)),sum_v v (fun a => ∑ j, g a (v j))]
  have ht (a : K) := sum_v v (fun b => ∑ k, f a b (v k))
  have hu (a b : K) := sum_v v (f a b)
  have hp (a : K) := sum_v v (g a)
  simp only [ht,hp]
  simp only [hu]
  have f1 : ∀ a b c : K, f a b c = if (a.val+b.val+c.val)%3=0 then 1 else 0 := by unfold f; decide
  have g1 : ∀ a b : K, g a b = if a.val=b.val then 1 else 0 := by unfold g; decide
  simp only [f1,g1,show (0:K).val=0 by decide,show (1:K).val=1 by decide,show (2:K).val=2 by decide]
  norm_num
  ring

namespace Design
variable (D : Design)
lemma zero_bound (f : D.rel → K) (h : ∀ v t (a : K), f (v + a • t) = f v + a * f t) :
    Fintype.card D.rel ≤ 3 * ∑ v, if f v = 0 then 1 else 0 := by
  by_cases hz : ∀ v, f v = 0
  · simp [hz]; omega
  push Not at hz
  obtain ⟨t,ht⟩ := hz
  have hh (v : D.rel) : 1 ≤ ∑ a : K, if f (v+a • t) = 0 then 1 else (0:ℕ) := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_pos.mpr
    refine ⟨-(f v) / f t, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [h,div_mul_cancel₀ _ ht,add_neg_cancel]
  have hh' := sum_le_sum (s := (univ : Finset D.rel)) (fun v _ => hh v)
  rw [sum_comm] at hh'
  have hs (a : K) : (∑ v, if f (v + a • t) = 0 then 1 else (0:ℕ)) = (∑ v, if f v = 0 then 1 else 0) := Equiv.sum_comp (Equiv.addRight (a • t)) (fun v => if f v = 0 then 1 else (0:ℕ))
  have ht2 := le_trans hh' (le_of_eq (sum_congr rfl (fun a _ => hs a)))
  simpa only [sum_const,smul_eq_mul,mul_one,card_univ,show Fintype.card K = 3 by decide] using ht2
end Design
end P29
namespace P29.Design
open Finset
open scoped Classical
variable (D : Design)

def g (i j : R) : ℕ := ∑ b ∈ D.blocks 2, if i ∈ D.x b ∧ j ∈ D.x b ∧ i ≠ j then 1 else 0

lemma xt (b : B) (hb : b ∈ D.blocks 2) : (D.x b).card = 3 := by
  have h : (D.x b).card + (D.y b).card = 5 := D.wt b
  have ht : (D.y b).card = 2 := (mem_filter.mp hb).2
  omega

lemma g_sum : ∑ i, ∑ j, D.g i j = (D.blocks 2).card * 6 := by
  have h (S : Finset R) (hs : S.card = 3) : (∑ i, ∑ j, if i ∈ S ∧ j ∈ S ∧ i ≠ j then 1 else (0:ℕ)) = 6 := by
    have hh i : (∑ j, if i ∈ S ∧ j ∈ S ∧ i ≠ j then 1 else (0:ℕ)) = if i ∈ S then 2 else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      by_cases hi : i ∈ S
      · rw [if_pos hi,show (univ.filter fun j => i ∈ S ∧ j ∈ S ∧ i ≠ j) = S.erase i by ext; simp [hi,and_comm,ne_comm],card_erase_of_mem hi,hs]
      · simp [hi]
    simp_rw [hh]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,hs]
  unfold g
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm,sum_congr rfl (fun b hb => h _ (D.xt b hb)),sum_const,smul_eq_mul]

lemma g_wit (i j : R) (h : D.g i j ≠ 0) : D.g i j = 1 ∧ i ≠ j ∧ ∃ k, ∀ v : D.rel, tc v.val i j k = 1 := by
  let S := (D.blocks 2).filter fun b => i ∈ D.x b ∧ j ∈ D.x b ∧ i ≠ j
  have he : D.g i j = S.card := by unfold g; rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [he] at h ⊢
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨h0,hi,hj,hij⟩ := mem_filter.mp hb
  have hs : S ⊆ D.X i ∩ D.X j := by
    intro z hz
    obtain ⟨_,hu,hv,_⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩
  have hc := card_le_card hs
  rw [D.xx _ _ hij] at hc
  refine ⟨by omega,hij,?_⟩
  have hj' : j ∈ (D.x b).erase i := mem_erase.mpr ⟨Ne.symm hij,hj⟩
  have hh : (((D.x b).erase i).erase j).card = 1 := by rw [card_erase_of_mem hj',card_erase_of_mem hi,D.xt b h0]
  obtain ⟨k,hk⟩ := card_eq_one.mp hh
  refine ⟨k, fun v => ?_⟩
  have heq : ∑ r ∈ D.x b, v.val r = 0 := v.property b
  rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj',hk,sum_singleton] at heq
  unfold tc
  rw [if_pos (by rw [← heq]; ac_rfl)]
end P29.Design
namespace P29.Design
open Finset
open scoped Classical
variable (D : Design)

lemma pc_bound (i j : R) :
    Fintype.card D.rel * (1 + (if i=j then 2 else 0)) ≤ 3 * ∑ v : D.rel, pc v.val i j := by
  by_cases h : i=j
  · simp [h,pc,mul_comm]
  · have he := D.zero_bound (fun v => v.val i - v.val j) (by
      intro v t a; change (v.val i + a * t.val i) - (v.val j + a * t.val j) = _; ring)
    simpa only [h,ite_false,add_zero,mul_one,pc,sub_eq_zero] using he

lemma tc_bound (i j : R) :
    Fintype.card D.rel * (21 + (if i=j then 2 else 0) + 2*D.g i j) ≤ 3 * ∑ k, ∑ v : D.rel, tc v.val i j k := by
  have base k : Fintype.card D.rel ≤ 3 * ∑ v : D.rel, tc v.val i j k := by
    exact D.zero_bound (fun v => v.val i + v.val j + v.val k) (by
      intro v t a
      change (v.val i + a * t.val i) + (v.val j + a * t.val j) + (v.val k + a * t.val k) = _
      ring)
  have ex r (hr : ∀ v : D.rel, tc v.val i j r = 1) :
      Fintype.card D.rel * 23 ≤ 3 * ∑ k, ∑ v : D.rel, tc v.val i j k := by
    have h := sum_le_sum (s := (univ.erase r)) (fun k _ => base k)
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at h
    rw [← sum_erase_add _ _ (mem_univ r),sum_congr rfl (fun v _ => hr v),sum_const,smul_eq_mul,card_univ,mul_one]
    change 20 * Fintype.card D.rel ≤ 3 * ∑ k ∈ univ.erase r, ∑ v : D.rel, tc v.val i j k at h
    omega
  by_cases h : D.g i j = 0
  · rw [h,mul_zero,add_zero]
    by_cases e : i=j
    · subst j
      rw [if_pos rfl]
      exact ex i (fun v => if_pos ((show ∀ a : K, a+a+a=0 by decide) _))
    · have ht := sum_le_sum (s := (univ : Finset R)) (fun k _ => base k)
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at ht
      rw [if_neg e,add_zero,mul_comm]
      exact ht
  · obtain ⟨hg,he,k,hk⟩ := D.g_wit i j h
    rw [hg,if_neg he]; exact ex k hk

lemma score_lower : 13686 * Fintype.card D.rel ≤ 3 * ∑ v : D.rel, score v.val := by
  have hp := sum_le_sum (s := (univ : Finset R)) fun i _ => sum_le_sum (s := (univ : Finset R)) fun j _ => D.pc_bound i j
  have ht := sum_le_sum (s := (univ : Finset R)) fun i _ => sum_le_sum (s := (univ : Finset R)) fun j _ => D.tc_bound i j
  simp only [← mul_sum,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,D.g_sum,R] at hp ht
  have hs := D.block_stats.2
  simp only [score_eq,sum_add_distrib,← mul_sum]
  conv_rhs => arg 2; arg 1; rw [sum_comm]; arg 2; ext i; rw [sum_comm]; arg 2; ext j; rw [sum_comm]
  conv_rhs => arg 2; arg 2; arg 2; rw [sum_comm]; arg 2; ext i; rw [sum_comm]
  nlinarith [Nat.mul_le_mul_left (Fintype.card D.rel) hs]

lemma impossible (hn : 243 ≤ Fintype.card D.rel) : False := by
  have ht := D.score_lower
  have hu := D.score_upper hn
  omega
end P29.Design
