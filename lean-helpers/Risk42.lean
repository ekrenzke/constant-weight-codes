import Plane43

namespace ExtendPlane
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {C : Finset (Finset α)}

def energy (C : Finset (Finset α)) := ∑ A ∈ C, miss C A

def lost (C : Finset (Finset α)) (i : α) (B : Finset α) : ℤ :=
    ∑ A ∈ link C i, if #(A ∩ B) = 0 then 1 else 0

omit [Fintype α] in
lemma lost_pos (C : Finset (Finset α)) (i : α) (B : Finset α) : 0 ≤ lost C i B := by
  apply sum_nonneg; intros; split <;> norm_num

omit [Fintype α] in
lemma lost_sum (C : Finset (Finset α)) (i : α) : ∑ B ∈ C, lost C i B = risk C i := by
  unfold lost
  rw [sum_comm, risk, ← sum_filter]
  simp only [link,miss,count]

lemma lost_eq (h : Pack C) {i} (hi : defect C i = 1) {B} (hb : B ∈ C) :
    (#(B ∩ extra C i) : ℤ) = 1 + lost C i B := by
  have e := cover_sum h i B
  have t : ∑ A ∈ link C i, (#(B ∩ A) : ℤ) + lost C i B =
      ∑ A ∈ link C i, (1 + if A = B then 6 else 0 : ℤ) := by
    rw [lost, ← sum_add_distrib]
    apply sum_congr rfl
    intro A ha
    by_cases eq : A = B
    · subst A; simp [h.w _ hb]
    have := h.p _ (mem_filter.mp ha).1 _ hb eq
    rw [inter_comm B A, ite_eq_right eq]
    split <;> omega
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,show (#(link C i) : ℤ) = deg C i from rfl] at t
  simp only [sum_ite_eq',show B ∈ link C i ↔ i ∈ B by simp [link,hb]] at t
  rw [h.w _ hb] at e
  unfold defect at hi
  by_cases hx : i ∈ B <;> simp [hx] at e t <;> omega

omit [Fintype α] in
lemma lost_recount (s B : Finset α) :
    ∑ i ∈ s, lost C i B = ∑ A ∈ C, if #(A ∩ B) = 0 then (#(s ∩ A) : ℤ) else 0 := by
  simp only [lost,link,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  by_cases h : #(A ∩ B) = 0 <;> simp [h]

omit [Fintype α] in
lemma miss_bound (h : Pack C) {B} (hb : B ∈ C) : 2 * miss C B ≤ energy C := by
  have le (A) (ha : A ∈ C) : (if #(B ∩ A) = 0 then 1 else 0 : ℤ) +
      (if A = B then miss C B else 0) ≤ miss C A := by
    by_cases he : A = B
    · subst A; simp [h.w _ hb]
    rw [ite_eq_right he,add_zero]
    rw [miss,count,inter_comm]
    exact single_le_sum (f:=fun X => if #(A ∩ X) = 0 then 1 else 0)
      (fun _ _ => by split <;> norm_num) hb
  have t := sum_le_sum le
  rw [sum_add_distrib,← count,sum_ite_eq',ite_eq_left hb] at t
  unfold energy miss at *; omega

omit [Fintype α] in
lemma empty_deg (o : α) (ho : ∀ A ∈ C, o ∉ A) : defect C o = 7 := by
  simp [defect,deg,filter_eq_empty_iff.mpr ho]

lemma spare (o : α) (ho : ∀ A ∈ C, o ∉ A) (i : α) : o ∈ extra C i :=
  mem_filter.mpr ⟨mem_univ _,Or.inr ((pair_iff _ _).mpr (fun A ha _ => ho A ha))⟩

lemma ge_one (hn : Fintype.card α = 43) (h : Pack C) (o : α) (ho : ∀ A ∈ C, o ∉ A)
    (i : α) : 1 ≤ defect C i := by
  have := regular hn h i
  by_contra! z
  have e := spare o ho i
  rw [singleton_extra hn h (by omega),mem_singleton] at e
  subst i; have := empty_deg o ho; omega

set_option maxHeartbeats 1000000 in
lemma no_unit (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33)
    (o : α) (ho : ∀ A ∈ C, o ∉ A) (he : energy C ≤ 6) {i}
    (hi : defect C i = 1) (hr : risk C i = 1) : False := by
  let N := extra C i
  have ns : #N = 7 := by
    have := extra_size hn h i
    unfold defect at hi; unfold N; omega
  have nd : ∑ j ∈ N, defect C j = 15 := by
    have := risk_eq hn h i
    rw [hi,hr,hc] at this
    unfold defect at hi; unfold N; omega
  have ls := (lost_sum C i).trans hr
  obtain ⟨B,hb,pos⟩ : ∃ B ∈ C, 0 < lost C i B := by
    by_contra! bad
    have := sum_nonpos bad
    omega
  have lb := single_le_sum (f:=lost C i) (fun A _ => lost_pos C i A) hb
  have an (A) (ha : A ∈ C) (hne : A ≠ B) : #(A ∩ N) = 1 := by
    have t := sum_le_sum_of_subset_of_nonneg (s:={A,B}) (t:=C) (f:=lost C i)
      (insert_subset ha (singleton_subset_iff.mpr hb)) (fun X _ _ => lost_pos C i X)
    rw [sum_pair hne] at t
    have := lost_eq h hi ha
    have := lost_pos C i A
    unfold N; omega
  have bn : #(N ∩ B) = 2 := by
    rw [inter_comm]; have := lost_eq h hi hb; unfold N; omega
  let S := N \ B
  have sc : #S = 5 := by have := card_sdiff_add_card_inter N B; unfold S; omega
  have sub (j) (hj : j ∈ N) : S ⊆ extra C j := by
    intro x hx
    by_cases eq : x = j
    · subst x; exact self_extra j
    refine mem_filter.mpr ⟨mem_univ _,Or.inr ((pair_iff _ _).mpr ?_)⟩
    intro A ha ja xa
    have t := an A ha (by rintro rfl; exact (mem_sdiff.mp hx).2 xa)
    exact eq (card_le_one_iff.mp t.le (mem_inter.mpr ⟨xa,(mem_sdiff.mp hx).1⟩) (mem_inter.mpr ⟨ja,hj⟩))
  have lsj (j) (hj : j ∈ S) (dj : defect C j = 1) : lost C j B = 1 := by
    obtain ⟨jn,jb⟩ := mem_sdiff.mp hj
    have all : N ⊆ extra C j := by
      intro x hx
      by_cases eq : x = j
      · subst x; exact self_extra j
      refine mem_filter.mpr ⟨mem_univ _,Or.inr ((pair_iff _ _).mpr ?_)⟩
      intro A ha ja xa
      have t := an A ha (by rintro rfl; exact jb ja)
      exact eq (card_le_one_iff.mp t.le (mem_inter.mpr ⟨xa,hx⟩) (mem_inter.mpr ⟨ja,jn⟩))
    have eq : N = extra C j := eq_of_subset_of_card_le all (by
      have := extra_size hn h j; unfold defect at dj; omega)
    have t := lost_eq h dj hb
    rw [← eq,inter_comm] at t; omega
  have sl : ∑ j ∈ S, lost C j B ≤ miss C B := by
    rw [lost_recount,miss,count]
    apply sum_le_sum
    intro A ha
    rw [inter_comm B A]
    split
    · next eq =>
        have suba : S ∩ A ⊆ N ∩ A := fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩
        have e := card_le_card suba
        rw [inter_comm N A, an A ha (by rintro rfl; simp [h.w _ hb] at eq)] at e; omega
    · exact le_rfl
  have so : o ∈ S := mem_sdiff.mpr ⟨spare o ho i,ho B hb⟩
  have lower (j) (hj : j ∈ S) : (2 + if j = o then 5 else 0 : ℤ) ≤ defect C j + lost C j B := by
    have := lost_pos C j B
    by_cases eq : j = o
    · subst j; rw [empty_deg o ho]; simp; omega
    rw [ite_eq_right eq]
    have := ge_one hn h o ho j
    by_cases dj : defect C j = 1
    · rw [lsj j hj dj]; omega
    omega
  have t := sum_le_sum lower
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sc,sum_ite_eq',ite_eq_left so,sum_add_distrib] at t
  have d : ∑ j ∈ S, defect C j + ∑ j ∈ N ∩ B, defect C j = 15 := by
    rw [← sum_union (show Disjoint S (N ∩ B) by unfold S; simp [disjoint_left]; tauto),show S ∪ (N ∩ B) = N by ext; simp [S],nd]
  have := miss_bound h hb
  obtain ⟨j,hj,dj⟩ : ∃ j ∈ N ∩ B, defect C j = 1 := by
    by_contra! bad
    have le := sum_le_sum (s:=N ∩ B) (f:=fun _ => (2 : ℤ)) (g:=defect C)
      (fun x hx => by have := bad x hx; have := ge_one hn h o ho x; omega)
    rw [sum_const,nsmul_eq_mul,bn] at le; omega
  obtain ⟨jn,jb⟩ := mem_inter.mp hj
  have left := sub j jn
  have more (x) : 0 ≤ defect C x - 1 := by have := ge_one hn h o ho x; omega
  have q := sum_le_sum_of_subset_of_nonneg (f:=fun x => defect C x - 1) left (fun x _ _ => more x)
  rw [sum_sub_distrib,sum_const,sc,sum_sub_distrib,sum_const] at q
  have eq := risk_eq hn h j
  rw [dj,hc] at eq
  have := risk_ge j hb jb
  have := extra_size hn h j
  unfold defect at dj
  simp only [nsmul_eq_mul] at q
  omega
