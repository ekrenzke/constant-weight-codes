import Tot25
open Finset CWBounds
namespace Shell25
variable {C : Fam} {X Y U : W}

private theorem apart (hc : IsCode 25 6 10 C) (hx : X ∈ C) (hy : Y ∈ C) (h : X ≠ Y) :
    (X ∩ Y).card ≤ 7 := by
  have hp := (hc.2 X hx Y hy h).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter X Y
  have tq := card_sdiff_add_card_inter Y X
  rw [inter_comm] at tq
  have := hc.1 X hx
  have := hc.1 Y hy
  omega

private theorem topOverlap (hc : IsCode 25 6 10 C) (hx : X ∈ C) (hu : U.card = 12)
    (hs : X ⊆ U) (hy : Y ∈ C) (ne : X ≠ Y) :
    (U ∩ Y).card ≤ 9 ∧ ((U ∩ Y).card = 9 → (X ∩ Y).card = 7) := by
  have := apart hc hx hy ne
  have := card_le_card (union_subset hs (inter_subset_left : U ∩ Y ⊆ U))
  have h := card_inter_add_card_union X (U ∩ Y)
  rw [← inter_assoc, inter_eq_left.mpr hs, hc.1 X hx] at h
  omega

private theorem midsOfTop (hc : IsCode 25 6 10 C) (hx : X ∈ C) (hu : U.card = 12)
    (hs : X ⊆ U) (f : W → ℤ) :
    ∑ S ∈ midU C U, f S = ∑ x ∈ X, f (U.erase x) := by
  symm
  refine sum_bij (fun x _ => U.erase x) ?_ ?_ ?_ (by intros; rfl)
  · intro x h
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, by rw [card_erase_of_mem (hs h),hu]⟩, ?_⟩,erase_subset _ _⟩
    intro Y hy sub
    by_cases eq : X = Y
    · subst Y; exact notMem_erase x U (sub h)
    have hb := (topOverlap hc hx hu hs hy eq).1
    rw [inter_eq_right.mpr (sub.trans (erase_subset _ _)),hc.1 Y hy] at hb
    omega
  · intro x hx y _ e; exact (erase_inj U (hs hx)).mp e
  · intro S h
    obtain ⟨hm, sb⟩ := mem_filter.mp h
    obtain ⟨hcS,ha⟩ := mem_filter.mp hm
    have hsS := (mem_powersetCard.mp hcS).2
    have xout : ∃ x ∈ X, x ∉ S := by simpa [Finset.subset_iff] using ha X hx
    obtain ⟨x,xm,xn⟩ := xout
    refine ⟨x,xm,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · exact fun a ha => mem_erase.mpr ⟨fun e => xn (e ▸ ha), sb ha⟩
    · rw [card_erase_of_mem (hs xm),hu,hsS]

private theorem contrib (hc : IsCode 25 6 10 C) (hx : X ∈ C) (hu : U.card = 12)
    (hs : X ⊆ U) (hy : Y ∈ C) :
    (∑ x ∈ X, if (U.erase x ∩ Y).card = 9 then (1:ℤ) else 0) =
      (if Y = X then 10 else 0) + 3 * (if (U ∩ Y).card = 9 then 1 else 0) := by
  by_cases e : Y = X
  · subst Y
    have h (x) (h : x ∈ X) : (U.erase x ∩ X).card = 9 := by
      rw [erase_inter, inter_eq_right.mpr hs, card_erase_of_mem h, hc.1 X hx]
    rw [sum_congr rfl (g := fun _ => (1:ℤ)) (fun x hx => ite_eq_left (h x hx))]
    simp [inter_eq_right.mpr hs,hc.1 X hx]
  rw [ite_eq_right e,zero_add]
  obtain ⟨bd,ov⟩ := topOverlap hc hx hu hs hy (Ne.symm e)
  by_cases m : (U ∩ Y).card = 9
  · rw [ite_eq_left m,sum_boole]
    have ef : X.filter (fun x => (U.erase x ∩ Y).card = 9) = X \ Y := by
      ext x; simp only [mem_filter,mem_sdiff,erase_inter]
      by_cases hx : x ∈ X
      · by_cases hy : x ∈ Y
        · simp [hx,hy,card_erase_of_mem (mem_inter.mpr ⟨hs hx, hy⟩ : x ∈ U ∩ Y),m]
        · simp [hx,hy,m]
      · simp [hx]
    rw [ef,card_sdiff,inter_comm Y X,ov m,hc.1 X hx]; norm_num
  · rw [ite_eq_right m,mul_zero]
    refine sum_eq_zero (fun x _ => ite_eq_right ?_)
    rw [erase_inter]; have := card_le_card (erase_subset x (U ∩ Y)); omega

private theorem satFormula (hc : IsCode 25 6 10 C) (ht : U ∈ tops C) :
    D C U = 39 - 3*t C U := by
  obtain ⟨u,X,hx,hs⟩ := mem_filter.mp ht
  have hu := (mem_powersetCard.mp u).2
  have eq : ∑ x ∈ X, t C (U.erase x) = 10 + 3*t C U := by
    unfold t
    simp only [← sum_boole]
    rw [sum_comm,sum_congr rfl (fun Y hy => contrib hc hx hu hs hy),sum_add_distrib, ← mul_sum]
    simp [hx]
  rw [D,midsOfTop hc hx hu hs,sum_sub_distrib,eq,sum_const,hc.1 X hx]; simp; ring

theorem defNonneg (hc : IsCode 25 6 10 C) (hu : U ∈ tops C) : 0 ≤ D C U := by
  have a := satFormula hc hu
  have b : 0 ≤ ∑ S ∈ midU C U, (5 - t C S) :=
    sum_nonneg fun S h => sub_nonneg.mpr (tle hc (mem_filter.mp h).1)
  unfold D at *; omega

/- Count pairs by their common 7-sets. At the target size a 7-set occurs
   in just over four words on average; use the integral quadratic minorant. -/
private def inc (X B : W) : ℤ := if B ⊆ X then 1 else 0
private def ov (X Y : W) : ℤ := if (X ∩ Y).card = 7 then 1 else 0

private theorem seven (X : W) :
    ∑ B ∈ layer 7, inc X B = (X.card.choose 7 : ℤ) := by
  have h : (layer 7).filter (fun B => B ⊆ X) = X.powersetCard 7 := by
    ext B; simp [layer,mem_powersetCard,and_comm]
  unfold inc; rw [sum_boole,h,card_powersetCard]

private theorem twoSeven (hc : IsCode 25 6 10 C) (hx : X ∈ C) (hy : Y ∈ C) :
    (∑ B ∈ layer 7, inc X B * inc Y B) = (if Y = X then 120 else 0) + ov X Y := by
  have aux (B : W) : inc X B * inc Y B = inc (X ∩ Y) B := by
    simp only [inc,subset_inter_iff]; split_ifs <;> norm_num1
    all_goals tauto
  rw [sum_congr rfl (fun B _ => aux B),seven]
  unfold ov
  by_cases h : Y = X
  · subst Y; rw [inter_self,hc.1 X hx,ite_eq_left (rfl : X = X)]; decide
  · rw [ite_eq_right h]
    have := apart hc hx hy (Ne.symm h)
    by_cases h : (X ∩ Y).card = 7
    · simp [h]
    · rw [Nat.choose_eq_zero_of_lt (by omega : (X ∩ Y).card < 7),ite_eq_right h]; norm_num

private theorem pairBound (hc : IsCode 25 6 10 C) :
    8*120*(C.card : ℤ) - 20*480700 ≤ ∑ X ∈ C, ∑ Y ∈ C, ov X Y := by
  let r (B : W) := ∑ X ∈ C, inc X B
  have a : ∑ B ∈ layer 7, r B = C.card * (120 : ℤ) := by
    unfold r; rw [sum_comm]
    have u (X) (hx : X ∈ C) : ∑ B ∈ layer 7, inc X B = 120 := by
      rw [seven,hc.1 X hx]; decide
    rw [sum_congr rfl u]; simp
  have b : ∑ B ∈ layer 7, r B*r B = C.card * (120 : ℤ) + ∑ X ∈ C, ∑ Y ∈ C, ov X Y := by
    unfold r
    simp only [sum_mul]; simp only [mul_sum]
    rw [sum_comm]
    have u (X) (hx : X ∈ C) : (∑ B ∈ layer 7, ∑ Y ∈ C, inc X B * inc Y B) =
        120 + ∑ Y ∈ C, ov X Y := by
      rw [sum_comm,sum_congr rfl (fun Y hy => twoSeven hc hx hy),sum_add_distrib]; simp [hx]
    rw [sum_congr rfl u,sum_add_distrib]; simp
  have point (B) (_ : B ∈ layer 7) : 9*r B - 20 ≤ r B*r B := by
    rcases show r B ≤ 4 ∨ 5 ≤ r B by omega with h|h
    · nlinarith [mul_nonneg (show 0 ≤ 4-r B by omega) (show 0 ≤ 5-r B by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ r B-4 by omega) (show 0 ≤ r B-5 by omega)]
  have num : (layer 7).card = 480700 := by
    rw [layer,card_powersetCard,card_univ,Fintype.card_fin]; decide
  have t := sum_le_sum point
  rw [sum_sub_distrib,← mul_sum,a,b,sum_const,num] at t
  norm_num at t; linarith

private theorem countTops (hc : IsCode 25 6 10 C) (hx : X ∈ C) :
    ((tops C).filter (fun U => X ⊆ U)).card ≤ 105 := by
  have num : ((univ \ X).powersetCard 2).card = 105 := by
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hc.1 X hx]; decide
  rw [← num]
  apply card_le_card_of_surjOn (fun A => X ∪ A)
  intro U hm
  obtain ⟨hu,sub⟩ := mem_filter.mp hm
  have eq := (mem_powersetCard.mp (mem_filter.mp hu).1).2
  refine ⟨U \ X,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset sub⟩
  · exact fun x h => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
  · rw [card_sdiff_of_subset sub,eq,hc.1 X hx]

private theorem pairTops (hc : IsCode 25 6 10 C) (hx : X ∈ C) (hy : Y ∈ C) :
    3 * ov X Y ≤ ∑ U ∈ (tops C).filter (fun U => X ⊆ U),
      if (U ∩ Y).card = 9 then (1:ℤ) else 0 := by
  unfold ov
  rw [sum_boole]
  by_cases h : (X ∩ Y).card = 7
  · rw [ite_eq_left h,mul_one]
    have num : ((Y \ X).powersetCard 2).card = 3 := by
      rw [card_powersetCard,card_sdiff,h,hc.1 Y hy]; decide
    apply Int.ofNat_le.mpr; change (3:ℕ) ≤ _
    rw [← num]
    have aux {A : W} (ha : A ∈ (Y \ X).powersetCard 2) : Disjoint X A ∧ A ⊆ Y := by
      have sub := (mem_powersetCard.mp ha).1
      exact ⟨disjoint_left.mpr fun x hx ha => (mem_sdiff.mp (sub ha)).2 hx,
        fun x ha => (mem_sdiff.mp (sub ha)).1⟩
    apply card_le_card_of_injOn (fun A => X ∪ A)
    · intro A ha
      obtain ⟨ds,sb⟩ := aux ha
      have n := (mem_powersetCard.mp ha).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _,?_⟩,X,hx,subset_union_left⟩,subset_union_left⟩,?_⟩
      · rw [card_union_of_disjoint ds,hc.1 X hx,n]
      · rw [union_inter_distrib_right,inter_eq_left.mpr sb,
          card_union_of_disjoint (ds.mono_left inter_subset_left),h,n]
    · intro A ha B hb eq
      have l (A : W) (ha : A ∈ (Y \ X).powersetCard 2) : (X ∪ A) \ X = A := by
        ext a; have h : a ∈ X → a ∉ A := fun h => disjoint_left.mp (aux ha).1 h
        simp only [mem_sdiff,mem_union]; tauto
      change X ∪ A = X ∪ B at eq
      rw [← l A ha,eq,l B hb]
  · rw [ite_eq_right h,mul_zero]; positivity

private theorem byWord (hc : IsCode 25 6 10 C) (f : W → ℤ) :
    ∑ U ∈ tops C, f U = ∑ X ∈ C, ∑ U ∈ (tops C).filter (fun U => X ⊆ U), f U := by
  simp only [sum_filter]
  rw [sum_comm (s := C)]
  refine sum_congr rfl ?_
  intro U hu
  obtain ⟨hu,X,hx,hs⟩ := mem_filter.mp hu
  rw [sum_eq_single_of_mem X hx,ite_eq_left hs]
  intro Y hy ne
  refine ite_eq_right (fun h => ?_)
  have b := (topOverlap hc hx (mem_powersetCard.mp hu).2 hs hy (Ne.symm ne)).1
  rw [inter_eq_right.mpr h,hc.1 Y hy] at b; omega

private theorem byX (hc : IsCode 25 6 10 C) (hx : X ∈ C) :
    (∑ U ∈ (tops C).filter (fun U => X ⊆ U), D C U) ≤
      39*105 - 9*∑ Y ∈ C, ov X Y := by
  let a := (tops C).filter (fun U => X ⊆ U)
  have lower : 3*∑ Y ∈ C, ov X Y ≤ ∑ U ∈ a, t C U := by
    rw [mul_sum]
    unfold t
    simp only [← sum_boole]
    rw [sum_comm (s := a)]
    exact sum_le_sum fun Y hy => pairTops hc hx hy
  have h (U) (hu : U ∈ a) := satFormula hc (mem_filter.mp hu).1
  change (∑ U ∈ a, D C U) ≤ _
  rw [sum_congr rfl h,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have upper : (a.card : ℤ) ≤ 105 := by exact_mod_cast countTops hc hx
  linarith

theorem defBudget (hc : IsCode 25 6 10 C) (hm : C.card = 19037) :
    (∑ U ∈ tops C, D C U) ≤ 2835 := by
  rw [byWord hc]
  refine (sum_le_sum (fun X hx => byX hc hx)).trans ?_
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hp := pairBound hc
  have n : (C.card : ℤ) = 19037 := by exact_mod_cast hm
  linarith

end Shell25
#print axioms Shell25.defNonneg
#print axioms Shell25.defBudget
