import Pair32
namespace Cap32.State
open ExtendPlane Finset
variable (P : State)
theorem budget32 : 2 * P.sp + energy P.C ≤ 12 := by
  unfold sp
  have hc := P.size
  have h := P.pack
  have ho := P.ho
  have t (i : Pt) (_ : i ∈ (univ : Finset Pt)) :
      2 * surplus P.C P.o i + (if i = P.o then 30 else 0) ≤ defect P.C i * (defect P.C i - 2) - defect P.C i + 2 := by
    by_cases he : i = P.o
    · subst i; simp [surplus, empty_deg P.o ho]
    have hd := ge_one hn h P.o ho i
    simp only [surplus,ite_eq_right he]
    rcases show defect P.C i = 1 ∨ defect P.C i = 2 ∨ 3 ≤ defect P.C i by omega with e|e|e
    · norm_num [e]
    · norm_num [e]
    rw [max_eq_right (by omega)]
    nlinarith
  have s := sum_le_sum t
  rw [sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left (mem_univ P.o),sum_add_distrib,sum_sub_distrib,
    total hn h,hc,sum_const,nsmul_eq_mul,card_univ,hn] at s
  have m := moments hn h
  rw [hc] at m
  unfold mass energy; omega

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

theorem highs : (#P.H : ℤ) = 14 + P.sp := by
  have h := P.dsum (mem_univ P.o)
  rw [univ_inter,card_univ,hn,total hn P.pack,P.size] at h
  unfold sp mass; omega

theorem riskGrp {i : Pt} (hi : i ∈ P.H) : (#(P.grp i) : ℤ) = 2 + risk P.C i + ∑ x ∈ extra P.C i, surplus P.C P.o x := by
  have h := P.dsum (P.oX i)
  rw [P.X7 hi] at h
  have u := P.Xsum hi
  unfold grp; omega

theorem Rcalc : P.R = ∑ A ∈ P.C, miss P.C A * P.n A := by
  unfold R risk
  rw [sum_comm]
  apply sum_congr rfl; intro A _
  unfold n
  rw [inter_comm,←filter_mem_eq_inter,←sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem sum_grps (f : Pt → ℤ) : ∑ G ∈ P.groups, ∑ i ∈ G, f i = ∑ i ∈ P.H, f i := by
  have hv : P.groups.biUnion id = P.H := by
    ext i
    constructor
    · intro hi
      obtain ⟨G,hG,h⟩ := mem_biUnion.mp hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hG
      exact (mem_inter.mp h).2
    · intro hi; exact mem_biUnion.mpr ⟨_,P.gm hi,P.self hi⟩
  have hd : (P.groups : Set Line).PairwiseDisjoint id := by
    intro G hg G' hg' hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg'
    apply disjoint_left.mpr; intro x hx hy
    obtain ⟨xi,xh⟩ := mem_inter.mp hx
    obtain ⟨xj,_⟩ := mem_inter.mp hy
    exact hne ((P.grp_eq hi xh xi).trans (P.grp_eq hj xh xj).symm)
  simpa only [hv,id_eq] using (sum_biUnion (f := f) hd).symm

theorem Rlow : 42 - 6 * P.g ≤ P.R ∧ 70 - 12 * P.g ≤ P.R := by
  have mins (G : Line) (hg : G ∈ P.groups) :
      ∃ i ∈ P.H, P.grp i = G ∧ ∀ j ∈ G, risk P.C i ≤ risk P.C j := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hg
    obtain ⟨i,hi,h⟩ := exists_min_image (P.grp k) (risk P.C) ⟨_,P.self hk⟩
    obtain ⟨he,hi⟩ := mem_inter.mp hi
    exact ⟨i,hi,(P.grp_eq hk hi he).symm,h⟩
  choose! r hr hg hm using mins
  let t := fun G => risk P.C (r G)
  let Y := fun G => (extra P.C (r G)).erase P.o
  have hd : (P.groups : Set Line).PairwiseDisjoint Y := by
    intro G a K b hne
    have s := P.sep (hr G a) (hr K b) (by rw [hg G a,hg K b]; exact hne)
    apply disjoint_left.mpr; intro i hi hj
    obtain ⟨ine,hi⟩ := mem_erase.mp hi
    exact ine (mem_singleton.mp (s ▸ mem_inter.mpr ⟨hi,(mem_erase.mp hj).2⟩))
  have bounds : (∑ G ∈ P.groups, ∑ x ∈ Y G, surplus P.C P.o x) ≤ P.sp := by
    rw [← sum_biUnion hd]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => surplus_pos _ _)
  have tw (G : Line) (a : G ∈ P.groups) :
      (#G : ℤ) = 2 + t G + ∑ x ∈ Y G, surplus P.C P.o x := by
    have h := P.riskGrp (hr G a)
    rw [hg G a] at h
    unfold Y t
    rw [sum_erase_eq_sub (P.oX _),show surplus P.C P.o P.o = 0 by simp [surplus], sub_zero]
    exact h
  have u := sum_congr rfl tw
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at u
  have su := P.sum_grps (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,P.highs] at su
  have low : 14 - 2 * (#P.groups : ℤ) ≤ ∑ G ∈ P.groups, t G := by omega
  have gl (G : Line) (a : G ∈ P.groups) : (2+t G)*t G ≤ ∑ i ∈ G, risk P.C i := by
    have tp : 0 ≤ t G := sum_nonneg fun i _ => by split; exact miss_pos _; exact le_rfl
    have s := sum_le_sum (hm G a)
    rw [sum_const,nsmul_eq_mul,tw G a] at s
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sum_nonneg
      fun i _ => surplus_pos _ _)) tp) s
  have gr := sum_le_sum gl
  rw [P.sum_grps] at gr
  have ga (G : Line) (_ : G ∈ P.groups) : 3*t G ≤ (2+t G)*t G := by
    rcases show t G ≤ 0 ∨ 1 ≤ t G by omega with h|h <;> nlinarith
  have gb (G : Line) (_ : G ∈ P.groups) : 5*t G - 2 ≤ (2+t G)*t G := by
    rcases show t G ≤ 1 ∨ 2 ≤ t G by omega with h|h <;> nlinarith
  have ua := sum_le_sum ga
  have ub := sum_le_sum gb
  rw [←mul_sum] at ua
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at ub
  unfold R g; omega
end Cap32.State
#print axioms Cap32.State.Rlow
