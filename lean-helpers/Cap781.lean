import Seven31
open Finset ExtendPlane
namespace Cap31
variable {C : Finset (Finset P43)} {A V : Finset P43}

-- The singleton lines have degree one at the cap, odd degree elsewhere.
lemma toEight (hc : Pack C) (hv : #V = 7) (hf : ∀ i ∈ V, deg C i = 7)
    (hp : ∀ B ∈ C, #(B ∩ V) ≤ 2) : ∃ W : Finset P43, #W = 8 ∧ (∀ i ∈ W, deg C i = 7) ∧ ∀ B ∈ C, #(B ∩ W) ≤ 2 := by
  have hn : Fintype.card P43 = 43 := by simp [P43]
  let S := {B ∈ C | #(B ∩ V) = 1}
  have inc (i : P43) :
      (∑ B ∈ link C i, (#(V ∩ B) : ℤ)) = 7 + if i ∈ V then (6 : ℤ) else 0 := by
    have h := cover_sum hc i V
    by_cases hi : i ∈ V
    · have d := hf i hi
      rw [singleton_extra hn hc (by unfold defect;omega), inter_singleton_of_mem hi, card_singleton, hv, ite_eq_left hi] at h
      rw [ite_eq_left hi]; omega
    · have he : V ∩ extra C i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hj,hij⟩ := mem_inter.mp hj
        have t := (ExtendPlane.symm _ _).mp hij
        rw [singleton_extra hn hc (by simp [defect, hf j hj]), mem_singleton] at t
        exact hi (t ▸ hj)
      rw [he,card_empty,hv,ite_eq_right hi] at h
      rw [ite_eq_right hi]; omega
  have scale (i : P43) : deg S i +
      2 * (∑ B ∈ link C i, if #(B ∩ V) = 2 then (1 : ℤ) else 0) = 7 + if i ∈ V then (6 : ℤ) else 0 := by
    have eq : deg S i = ∑ B ∈ link C i, if #(B ∩ V) = 1 then (1 : ℤ) else 0 := by
      rw [← ExtendPlane.count]
      simp [deg,S,link,filter_filter,and_comm]
    rw [eq, mul_sum, ← sum_add_distrib, ← inc]
    apply sum_congr rfl
    intro B hb
    have := hp B (mem_filter.mp hb).1
    rw [inter_comm V B]
    split_ifs <;> omega
  have pos (i : P43) : 1 ≤ deg S i := by
    have a : 0 ≤ deg S i := by unfold deg; positivity
    have := scale i
    split at this <;> omega
  have one (i : P43) (hi : i ∈ V) : deg S i = 1 := by
    have e (B) (hb : B ∈ link C i) : (#(V ∩ B) : ℤ) = 1 + if #(B ∩ V) = 2 then 1 else 0 := by
      have := hp B (mem_filter.mp hb).1
      have h := card_pos.mpr (show (B ∩ V).Nonempty from ⟨i,mem_inter.mpr ⟨(mem_filter.mp hb).2,hi⟩⟩)
      rw [inter_comm V B]
      split <;> omega
    have a := inc i
    rw [sum_congr rfl e, sum_add_distrib,sum_const,nsmul_eq_mul,
      show (#(link C i) : ℤ) = deg C i from rfl, hf i hi,ite_eq_left hi] at a
    have b := scale i
    rw [ite_eq_left hi] at b
    omega
  have ns : #S = 7 := by
    have t := deg_sum (C:=S) V
    rw [sum_congr rfl one, sum_const,hv,sum_congr (s₁:=S) rfl
      (fun B hb => show (#(V ∩ B) : ℤ) = 1 by rw [inter_comm,(mem_filter.mp hb).2];rfl),sum_const] at t
    simp at t
    omega
  have sub : S ⊆ C := filter_subset _ _
  have co : S ⊆ core C := by
    intro B hb
    have u := (mem_filter.mp hb).2
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(B ∩ V) by omega)
    obtain ⟨hi,hv'⟩ := mem_inter.mp hi
    by_contra hn'
    have r : B ∈ rogue C := mem_filter.mpr ⟨sub hb,fun h => hn' (mem_filter.mpr ⟨sub hb,h⟩)⟩
    have := low hn hc r hi
    simp [defect,hf i hv'] at this
  have ws (B) (hb : B ∈ S) : (#B : ℤ) = 7 := by rw [hc.w B (sub hb)];rfl
  have lineSum (B) (hb : B ∈ S) : ∑ i ∈ B, deg S i = 13 := by
    have p (D) (hd : D ∈ S) : (#(B ∩ D) : ℤ) = 1 + if D = B then 6 else 0 := by
      by_cases h : D = B
      · subst D; simp [ws B hb]
      · rw [core_hit hc (sub hb) (co hd) (Ne.symm h),ite_eq_right h]; rfl
    rw [deg_sum,sum_congr rfl p,sum_add_distrib]
    simp [hb,ns]
  -- The first and second moments force a common intersection.
  have big : ∃ x, 7 ≤ deg S x := by
    by_contra! h
    have e (i : P43) (_ : i ∈ univ) : deg S i * deg S i ≤ 7 * deg S i - 6 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (pos i)) (sub_nonneg.mpr (show deg S i ≤ 6 by have := h i;omega))]
    have a := sum_le_sum e
    have t : ∑ i, deg S i = 49 := by
      have b := degrees (C:=S) (fun _ => 1)
      simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at b
      rw [b,sum_congr rfl ws,sum_const,ns];rfl
    rw [degrees,sum_congr rfl lineSum,sum_const,ns,sum_sub_distrib,← mul_sum,t,sum_const,card_univ,hn] at a
    norm_num at a
  obtain ⟨x,hx⟩ := big
  have xo : x ∉ V := fun h => by have := one x h;omega
  have xl : link S x ⊆ link C x := filter_subset_filter _ sub
  have xc := card_le_card xl
  change (#(link S x) : ℤ) ≥ 7 at hx
  have up := regular hn hc x
  change 0 ≤ 7 - (#(link C x) : ℤ) at up
  have eq : link S x = link C x := eq_of_subset_of_card_le xl (by omega)
  refine ⟨insert x V,by rw [card_insert_of_notMem xo,hv],?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · change (#(link C i) : ℤ) = 7; omega
    exact hf i hi
  · intro B hb
    by_cases h : x ∈ B
    · have p : B ∈ link S x := by rw [eq];exact mem_filter.mpr ⟨hb,h⟩
      have u : #(B ∩ V) = 1 := (mem_filter.mp (mem_filter.mp p).1).2
      rw [inter_insert_of_mem h]
      exact (card_insert_le _ _).trans (by omega)
    rw [inter_insert_of_notMem h]
    exact hp B hb
end Cap31
#print axioms Cap31.toEight
