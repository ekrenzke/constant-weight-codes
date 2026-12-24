import Class29
namespace P29.Design
open Finset
variable (D : Design)
set_option maxHeartbeats 1000000 in
lemma valid (v : R → K) (hv : v ∈ D.rel) : Valid (ct v 1) (ct v 2) := by
  let S := color v 1
  let T := color v 2
  let p := D.hit S
  let q := D.hit T
  let m b := (D.y b).card
  have he : S ∩ T = ∅ := by
    ext i
    simp only [S,T,mem_inter,mem_color,notMem_empty,iff_false]
    intro ⟨e,f⟩
    exact (by decide : (1:K) ≠ 2) (e.symm.trans f)
  have hh b : p b + q b + m b ≤ 5 := by
    have h := label_sum v (D.x b) (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one] at h
    have hh : (D.x b).card + (D.y b).card = 5 := D.wt b
    unfold p q hit S T m; omega
  have hr b : (p b : K) + 2*(q b : K) = 0 := by
    unfold p q hit S T
    rw [← label_sum_mod v (D.x b)]; exact hv b
  have h b := pattern (p b) (q b) (m b) (hh b) (hr b)
  have s0 := sum_le_sum (s := (univ : Finset B)) (fun b _ => (h b).1)
  have s1 := sum_le_sum (s := (univ : Finset B)) (fun b _ => (h b).2.1)
  have s2 := sum_congr (s₁ := (univ : Finset B)) rfl (fun b _ => (h b).2.2.1)
  have s3 := sum_congr (s₁ := (univ : Finset B)) rfl (fun b _ => (h b).2.2.2.1)
  have s4 := sum_congr (s₁ := (univ : Finset B)) rfl (fun b _ => (h b).2.2.2.2.1)
  have s5 := sum_congr (s₁ := (univ : Finset B)) rfl (fun b _ => (h b).2.2.2.2.2.1)
  have s6 := sum_congr (s₁ := (univ : Finset B)) rfl (fun b _ => (h b).2.2.2.2.2.2)
  simp only [sum_add_distrib,← mul_sum,p,q,m,D.hit_sum,D.hit_dot,inter_self,he,card_empty,mul_zero,add_zero] at s0 s1 s2 s3 s4 s5 s6
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at s0
  rw [← sum_filter, sum_const,smul_eq_mul,mul_one] at s1
  exact check_valid _ _ _ _ _ _ _ _ (by have := ct_sum v; omega) (s1.trans D.block_stats.1) s0 s2 s3 s4 s5 s6
end P29.Design
