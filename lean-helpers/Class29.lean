import Block29
namespace P29
open Finset

def Valid (p q : ℕ) :=
  (p=0 ∧ q=0) ∨ (p=6 ∧ q=6) ∨ (p=9 ∧ q=6) ∨ (p=6 ∧ q=9) ∨ (p=9 ∧ q=9) ∨
  (p=12 ∧ q=9) ∨ (p=9 ∧ q=12) ∨ (p=15 ∧ q=0) ∨ (p=0 ∧ q=15)

set_option maxHeartbeats 4000000 in
lemma check_valid (p q a b c k h j : ℕ) (s : p+q ≤ 21) (u : h+j ≤ 3)
    (e : a+b+c+k+h+j ≤ 39)
    (e1 : a+3*b+2*k+4*h+j = 7*p)
    (e2 : a+3*c+2*k+h+4*j = 7*q)
    (e3 : a+9*b+4*k+16*h+j = p*p+6*p)
    (e4 : a+9*c+4*k+h+16*j = q*q+6*q)
    (e5 : a+4*k+4*h+4*j = p*q) : Valid p q := by
  have hr : p%3 = q%3 := by omega
  have hv : p*p + q*q + 18*((p/3)*(q/3)) = 2*(p*q) + 9*((p/3)*(p/3)+(q/3)*(q/3)) := by
    have he : p + 3*(q/3) = q + 3*(p/3) := by omega
    have hf := congrArg (fun t : ℕ => t*t) he
    nlinarith [congrArg (fun t : ℕ => t * (p+q)) he, congrArg (fun t : ℕ => t * (3*(p/3)+3*(q/3))) he,
      congrArg (fun t : ℕ => t * p) he, congrArg (fun t : ℕ => t * q) he,
      congrArg (fun t : ℕ => t * (p/3)) he, congrArg (fun t : ℕ => t * (q/3)) he]
  have hq : q%3 = 0 := by omega
  clear hv hr
  obtain ⟨m,rfl⟩ : ∃ m, p=3*m := ⟨p/3, by omega⟩
  obtain ⟨n,rfl⟩ : ∃ n, q=3*n := ⟨q/3, by omega⟩
  have hm : m ≤ 7 := by omega
  have hn : n ≤ 7 := by omega
  unfold Valid
  interval_cases m <;> interval_cases n <;> omega
end P29
namespace P29
open Finset

def color (v : R → K) (j : K) : Finset R := univ.filter (fun i => v i = j)
@[simp] lemma mem_color {v : R → K} {j : K} {i} : i ∈ color v j ↔ v i = j := by simp [color]

lemma label_sum (v : R → K) (S : Finset R) (f : K → ℕ) :
    (∑ i ∈ S, f (v i)) = (S ∩ color v 0).card * f 0 + (S ∩ color v 1).card * f 1 + (S ∩ color v 2).card * f 2 := by
  have m (j : K) : (S ∩ color v j).card * f j = ∑ i ∈ S, if v i = j then f j else 0 := by
    rw [← sum_filter, sum_const,smul_eq_mul, show S.filter (fun i => v i = j) = S ∩ color v j by ext; simp]
  simp_rw [m,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : ∀ a : K, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases h (v i) with e|e|e <;> rw [e] <;> simp [show (0:K)≠2 by decide,show (1:K)≠2 by decide,show (2:K)≠0 by decide,show (2:K)≠1 by decide]

lemma ct_sum (v : R → K) : ct v 0 + ct v 1 + ct v 2 = 21 := by
  have h := label_sum v univ (fun _ => 1)
  simp only [univ_inter,mul_one,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,R] at h
  exact h.symm

lemma label_sum_mod (v : R → K) (S : Finset R) :
    (∑ i ∈ S, v i) = ((S ∩ color v 1).card : K) + 2*((S ∩ color v 2).card : K) := by
  have m (j : K) : ((S ∩ color v j).card : K) * j = ∑ i ∈ S, if v i = j then j else 0 := by
    rw [← sum_filter, sum_const,nsmul_eq_mul, show S.filter (fun i => v i = j) = S ∩ color v j by ext; simp]
  rw [mul_comm (2 : K),m 2, ← mul_one ((S ∩ color v 1).card : K), m 1, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => (show ∀ a : K, a = (if a = 1 then 1 else 0)+(if a = 2 then 2 else 0) by decide) (v i))

namespace Design
variable (D : Design)
def unit2 (a b p q : ℕ) : ℕ := if (p,q) = (a,b) then 1 else 0

lemma pattern (p q m : ℕ) (h : p+q+m ≤ 5) (e : (p : K)+2*(q : K)=0) :
    let a := unit2 1 1 p q
    let b := unit2 3 0 p q
    let c := unit2 0 3 p q
    let k := unit2 2 2 p q
    let u := unit2 4 1 p q
    let j := unit2 1 4 p q
    a+b+c+k+u+j ≤ 1 ∧ u+j ≤ (if m=0 then 1 else 0) ∧
    a+3*b+2*k+4*u+j = p ∧ a+3*c+2*k+u+4*j = q ∧
    a+9*b+4*k+16*u+j = p*p ∧ a+9*c+4*k+u+16*j = q*q ∧ a+4*k+4*u+4*j = p*q := by
  have h1 : p≤5 := by omega
  have h2 : q≤5 := by omega
  interval_cases p <;> interval_cases q <;> first | (exfalso; clear h h1 h2; revert e; decide) | (simp [unit2]; split <;> omega) | (simp [unit2] <;> omega)
end Design
end P29
