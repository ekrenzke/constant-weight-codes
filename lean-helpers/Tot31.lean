import Pair31
namespace Cap31.State
open ExtendPlane Finset
variable (P : State)
lemma dsum {S : Line} (h : P.o ∈ S) : (#(S ∩ P.H) : ℤ) = 2*#S + 5 + (∑ i ∈ S, surplus P.C P.o i) - ∑ i ∈ S, defect P.C i := by
  have t (i : Pt) (_ : i ∈ S) : (if i ∈ P.H then (1:ℤ) else 0) =
      2 + (if i = P.o then 5 else 0) + surplus P.C P.o i - defect P.C i := by
    by_cases hi : i = P.o
    · subst i; simp [P.onH, surplus, P.od]
    have := P.ge i
    simp only [surplus, ite_eq_right hi, P.hd]; split <;> omega
  have u := sum_congr rfl t
  rw [← count,filter_mem_eq_inter,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_const,
      nsmul_eq_mul,sum_ite_eq',ite_eq_left h] at u
  omega

theorem highs : (#P.H : ℤ) = 7 + P.sp := by
  have h := P.dsum (mem_univ P.o)
  rw [univ_inter,card_univ,hn,total hn P.pack,P.size] at h
  unfold sp mass; omega

theorem riskGrp {i : Pt} (hi : i ∈ P.H) : (#(P.grp i) : ℤ) = 1 + risk P.C i + ∑ x ∈ extra P.C i, surplus P.C P.o x := by
  have h := P.dsum (P.oX i)
  rw [P.X7 hi] at h
  have u := P.Xsum hi
  unfold grp; omega

end Cap31.State
