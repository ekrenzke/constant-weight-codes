import Risk42
namespace ExtendPlane
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {C : Finset (Finset α)}

def fresh (C : Finset (Finset α)) := {i ∈ (univ : Finset α) | defect C i = 1 ∧ risk C i = 0}.image (extra C)

def paid (C : Finset (Finset α)) (o i : α) : ℤ := 2 - defect C i + if i = o then 5 else 0

def unpaid (C : Finset (Finset α)) (i : α) : ℤ := if defect C i = 1 ∧ deg (fresh C) i = 0 then 1 else 0

lemma fresh_info (hn : Fintype.card α = 43) (h : Pack C) {A} (ha : A ∈ fresh C) :
    #A = 7 ∧ ∀ B ∈ C, #(B ∩ A) = 1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hd,hr⟩ := (mem_filter.mp hi).2
  refine ⟨?_,fun B hb => meets h i hd hr hb⟩
  have := extra_size hn h i
  unfold defect at hd; omega

lemma fresh_o (o : α) (ho : ∀ A ∈ C, o ∉ A) {A} (ha : A ∈ fresh C) : o ∈ A := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact spare o ho i

lemma fresh_pair (hn : Fintype.card α = 43) (h : Pack C)
    {A B} (ha : A ∈ fresh C) (hb : B ∈ fresh C) (hne : A ≠ B) : #(A ∩ B) ≤ 1 := by
  obtain ⟨w,m⟩ := fresh_info hn h ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  obtain ⟨hd,hr⟩ := (mem_filter.mp hi).2
  have d : deg C i = 6 := by unfold defect at hd; omega
  have t := cover_sum h i A
  have e (X) (hx : X ∈ link C i) : (#(A ∩ X) : ℤ) = 1 := by
    rw [inter_comm,m _ (mem_filter.mp hx).1]; simp
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,show (#(link C i) : ℤ) = deg C i from rfl,w,d] at t
  split at t
  · have : A = A ∩ extra C i := eq_of_subset_of_card_le inter_subset_left (by omega) |>.symm
    have s := extra_size hn h i
    exact (hne (eq_of_subset_of_card_le (this ▸ inter_subset_right) (by omega))).elim
  omega

lemma fresh_unique (hn : Fintype.card α = 43) (h : Pack C) (o : α) (ho : ∀ A ∈ C, o ∉ A)
    {i} (hi : i ≠ o) : deg (fresh C) i ≤ 1 := by
  have : #{B ∈ fresh C | i ∈ B} ≤ 1 := by
    apply card_le_one_iff.mpr
    intro A B ha hb
    obtain ⟨ha,ia⟩ := mem_filter.mp ha
    obtain ⟨hb,ib⟩ := mem_filter.mp hb
    by_contra hne
    exact hi (card_le_one_iff.mp (fresh_pair hn h ha hb hne) (mem_inter.mpr ⟨ia,ib⟩)
      (mem_inter.mpr ⟨fresh_o o ho ha,fresh_o o ho hb⟩))
  unfold deg; omega

lemma fresh_count (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33) : #(fresh C) ≤ 4 := by
  have dis : Disjoint C (fresh C) := by
    apply disjoint_left.mpr
    intro A ha hb
    have := (fresh_info hn h hb).2 _ ha
    simp [h.w _ ha] at this
  have pack : Pack (C ∪ fresh C) := by
    constructor
    · intro A ha
      rcases mem_union.mp ha with ha|ha
      · exact h.w _ ha
      · exact (fresh_info hn h ha).1
    · intro A ha B hb ne
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
      · exact h.p _ ha _ hb ne
      · exact ((fresh_info hn h hb).2 _ ha).le
      · rw [inter_comm]; exact ((fresh_info hn h ha).2 _ hb).le
      exact fresh_pair hn h ha hb ne
  by_contra! bad
  obtain ⟨F,sub,fc⟩ := exists_subset_card_eq (show 38 ≤ #(C ∪ fresh C) by rw [card_union_of_disjoint dis]; omega)
  exact start hn ⟨fun A ha => pack.w A (sub ha),fun A ha B hb => pack.p A (sub ha) B (sub hb)⟩ fc

lemma paid_sum (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33) (o : α) (ho : ∀ A ∈ C, o ∉ A) :
    ∑ i, paid C o i * deg (fresh C) i = 3 * #(fresh C) := by
  rw [degrees]
  have t (A) (ha : A ∈ fresh C) : ∑ i ∈ A, paid C o i = 3 := by
    have os := fresh_o o ho ha
    have w := (fresh_info hn h ha).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hd,hr⟩ := (mem_filter.mp hi).2
    have e := risk_eq hn h i
    rw [hd,hc,hr] at e
    unfold defect at hd
    unfold paid
    rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,w,sum_ite_eq',ite_eq_left os]
    omega
  rw [sum_congr rfl t,sum_const,nsmul_eq_mul,mul_comm]

lemma unpaid_sum (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33) (o : α) (ho : ∀ A ∈ C, o ∉ A) :
    21 ≤ 3 * (#(fresh C) : ℤ) + ∑ i, unpaid C i := by
  have t (i : α) (_ : i ∈ (univ : Finset α)) : paid C o i ≤ paid C o i * deg (fresh C) i + unpaid C i := by
    have : 0 ≤ deg (fresh C) i := by unfold deg; positivity
    by_cases eq : i = o
    · subst i; simp [paid,unpaid,empty_deg o ho]
    have := fresh_unique hn h o ho eq
    have := ge_one hn h o ho i
    unfold unpaid paid
    rw [ite_eq_right eq]
    rcases show deg (fresh C) i = 0 ∨ deg (fresh C) i = 1 by omega with e|e <;> rw [e] <;> split <;> omega
  have s := sum_le_sum t
  rw [sum_add_distrib,paid_sum hn h hc o ho] at s
  unfold paid at s
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,hn,total hn h,hc,sum_ite_eq',ite_eq_left (mem_univ _)] at s
  omega

lemma unpaid_risk (hn : Fintype.card α = 43) (h : Pack C) (hc : #C = 33)
    (o : α) (ho : ∀ A ∈ C, o ∉ A) (he : energy C ≤ 6) (i : α) :
    2 * unpaid C i ≤ unpaid C i * risk C i := by
  unfold unpaid
  split
  · next hyp =>
      have pos : 0 ≤ risk C i := by unfold risk miss; apply sum_nonneg; intros; split <;> positivity
      have nz : risk C i ≠ 0 := by
        intro z
        have m : extra C i ∈ fresh C := mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hyp.1,z⟩,rfl⟩
        have := card_pos.mpr (show {X ∈ fresh C | i ∈ X}.Nonempty from ⟨extra C i,mem_filter.mpr ⟨m,self_extra i⟩⟩)
        unfold deg at hyp; omega
      have ne : risk C i ≠ 1 := no_unit hn h hc o ho he hyp.1
      simp only [mul_one, one_mul]; omega
  simp
