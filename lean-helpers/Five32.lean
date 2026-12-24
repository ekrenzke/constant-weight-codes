import Add32
import Dis32

namespace Cap32.State
open ExtendPlane Finset
variable (P : State)

-- With no surplus, a group of size t contributes t(t-2) to the risk.
-- Subtract 3(t-2); the total remaining is zero, hence t=2 or t=3.
private lemma groupSizes5 (hg : P.g = 5) (hr : P.R = 12) (hs : P.sp = 0) :
    (∀ i ∈ P.H, risk P.C i ≤ 1) ∧ ∃ G ∈ P.groups, #G = 2 := by
  have hz (x : Pt) : surplus P.C P.o x = 0 := by
    have h := single_le_sum (f := surplus P.C P.o) (fun i _ => surplus_pos P.o i) (mem_univ x)
    change _ ≤ P.sp at h
    have := surplus_pos (C := P.C) P.o x
    omega
  have formula (i : Pt) (hi : i ∈ P.H) : risk P.C i = (#(P.grp i) : ℤ) - 2 := by
    have h := P.riskGrp hi
    simp only [hz, sum_const_zero] at h
    omega
  have eqG (G : Line) (hG : G ∈ P.groups) :
      ∑ i ∈ G, risk P.C i = (#G : ℤ) * (#G - (2:ℤ)) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hG
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨hji,hj'⟩ := mem_inter.mp hj
    rw [formula j hj', P.grp_eq hi hj' hji]
  have sumG : ∑ G ∈ P.groups, (#G : ℤ) = 14 := by
    have h := P.sum_grps (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [h,P.highs,hs,add_zero]
  have sumR : ∑ G ∈ P.groups, (#G : ℤ) * (#G - (2:ℤ)) = 12 := by
    rw [← sum_congr rfl eqG, P.sum_grps]
    exact hr
  have total : ∑ G ∈ P.groups, ((#G : ℤ) * (#G - (2:ℤ)) - 3 * #G + 6) = 0 := by
    unfold g at hg
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sumR,sumG,sum_const,nsmul_eq_mul,hg]
    norm_num
  have sizes (G : Line) (hG : G ∈ P.groups) : #G = 2 ∨ #G = 3 := by
    have pos (K : Line) (_ : K ∈ P.groups) : 0 ≤ (#K : ℤ) * (#K - (2:ℤ)) - 3 * #K + 6 := by
      by_cases h : (#K : ℤ) ≤ 2
      · nlinarith
      · have h' : (3:ℤ) ≤ #K := by omega
        nlinarith
    have hm := single_le_sum pos hG
    rw [total] at hm
    by_contra! hn
    rcases lt_or_ge (#G : ℤ) 2 with h|h
    · have : (#G : ℤ) ≤ 1 := by omega
      nlinarith
    · have : (#G : ℤ) ≥ 4 := by omega
      nlinarith
  constructor
  · intro i hi
    rw [formula i hi]
    have := sizes _ (P.gm hi)
    omega
  · by_contra! hn
    have he (G : Line) (hG : G ∈ P.groups) : (#G : ℤ) = 3 := by
      have := sizes G hG
      have := hn G hG
      omega
    unfold g at hg
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,hg] at sumG
    norm_num at sumG

-- Disjoint pairs must have a side containing no high point. These lines
-- alone consume at least six each out of 2E-R=12, so remove all of them.
theorem five (hg : P.g = 5) : False := by
  have hs : 0 ≤ P.sp := by unfold sp mass; exact sum_nonneg fun i _ => surplus_pos P.o i
  have hi := P.Rhi.2 hg.ge
  have lo := P.Rlow.1
  have bd := P.budget32
  have hr : P.R = 12 := by omega
  have he : energy P.C = 12 := by omega
  obtain ⟨hrisk,small⟩ := P.groupSizes5 hg hr (by omega)
  have large {A : Line} (ha : A ∈ P.C) (ha' : P.n A ≠ 0) : 1 < P.n A := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(A ∩ P.H) by unfold n at ha'; omega)
    obtain ⟨ia,ih⟩ := mem_inter.mp hi
    have := risk_ge i ha ia
    have := hrisk i ih
    have := P.nlow ha
    omega
  let Y := {A ∈ P.C | P.n A = 0}
  have cover (A : Line) (ha : A ∈ P.C) (B : Line) (hb : B ∈ P.C) (hd : #(A ∩ B) = 0) :
      A ∈ Y ∨ B ∈ Y := by
    by_cases hn : P.n A = 0
    · exact .inl (mem_filter.mpr ⟨ha,hn⟩)
    · exact .inr (mem_filter.mpr ⟨hb,(P.opposite32 ha hb hd).resolve_left (not_le.mpr (large ha hn))⟩)
  have cost (A : Line) (ha : A ∈ P.C) :
      6 * (if P.n A = 0 then (1:ℤ) else 0) ≤ 2 * miss P.C A - miss P.C A * P.n A := by
    split
    · rename_i h
      rw [h,mul_zero]
      have := P.nlow ha
      omega
    · by_cases hm : miss P.C A = 0
      · simp [hm]
      · have := (P.nmax (mem_filter.mpr ⟨ha,hm⟩)).2
        have := miss_pos (C := P.C) A
        nlinarith
  have hy : #Y ≤ 2 := by
    have hh := sum_le_sum cost
    rw [← mul_sum,← count,sum_sub_distrib,← mul_sum,← P.Rcalc,hr] at hh
    change 6 * (#Y : ℤ) ≤ 2 * energy P.C - 12 at hh
    omega
  refine P.add32 Y P.groups (filter_subset _ _) hy (Subset.refl _) ?_ cover ?_ small
  · unfold g at hg
    omega
  · intro i hi _ A ha ia B hb hd
    refine (cover A ha B hb hd).resolve_left ?_
    intro h
    have hn := (mem_filter.mp h).2
    have := card_pos.mpr (show (A ∩ P.H).Nonempty from ⟨i,mem_inter.mpr ⟨ia,hi⟩⟩)
    change P.n A = 0 at hn
    unfold n at hn
    omega

end Cap32.State
