import Stats58
open Finset
namespace P58.Design
variable (P : Design)

def u (i j : Pt) := (P.iso ∩ P.gap i ∩ P.gap j).card
def p (i j : Pt) := ∑ x ∈ P.high ∩ P.gap i, (P.high ∩ P.gap j ∩ P.gap x).card

private theorem highTwo {x : Pt} (hx : x ∈ P.high) : (P.gap x).card = 2 := by
  have hz : P.d x = 0 := by simpa [high, low] using hx
  rw [P.card_gap, hz]

private theorem gapSum (S U : Finset Pt) :
    ∑ j ∈ U, (S ∩ P.gap j).card = ∑ x ∈ S, (U ∩ P.gap x).card := by
  have e (T : Finset Pt) (i) : (T ∩ P.gap i).card = ∑ x ∈ T, if x ∈ P.gap i then 1 else 0 := by
    rw [← sum_filter]
    simp [filter_mem_eq_inter]
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro j _
  simp only [P.symm_gap x j]

theorem usymm (i j : Pt) : P.u i j = P.u j i := by
  unfold u; rw [inter_assoc, inter_comm (P.gap i), ← inter_assoc]

theorem psymm (i j : Pt) : P.p i j = P.p j i := P.gapSum _ _

theorem peven (i : Pt) : Even (P.p i i) := by
  let S := P.high ∩ P.gap i
  let f (x y : Pt) := if y ∈ P.gap x ∧ x < y then 1 else 0
  refine ⟨∑ x ∈ S, ∑ y ∈ S, f x y, ?_⟩
  change (∑ x ∈ S, (S ∩ P.gap x).card) = _
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have e : (S ∩ P.gap x) = S.filter fun y => y ∈ P.gap x := by ext; simp
  rw [e, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rcases lt_trichotomy x y with h|h|h
  · simp [f, h, not_lt.mpr h.le]
  · simp [f, h, gap]
  · simp [f, h, not_lt.mpr h.le, P.symm_gap x y]

theorem common {i j : Pt} (hi : i ∈ P.low) (hj : j ∈ P.low) (ne : i ≠ j) :
    (P.high ∩ P.gap i ∩ P.gap j).card = P.u i j := by
  unfold u
  congr 1
  ext x
  simp only [mem_inter, iso, mem_filter]
  constructor
  · rintro ⟨⟨hx,hxi⟩,hxj⟩
    have he : {i,j} = P.gap x := eq_of_subset_of_card_le
      (by simp [insert_subset_iff, (P.symm_gap _ _).mp hxi, (P.symm_gap _ _).mp hxj])
      (by simp [P.highTwo hx, ne])
    exact ⟨⟨⟨hx, by rw [← he]; simp [insert_subset_iff, hi, hj]⟩, hxi⟩, hxj⟩
  · rintro ⟨⟨⟨hx,_⟩,hxi⟩,hxj⟩
    exact ⟨⟨hx,hxi⟩,hxj⟩

private theorem udiag (i) : P.u i i = (P.iso ∩ P.gap i).card := by simp [u]

theorem usum (i) : ∑ j ∈ P.low, P.u i j = 2 * P.u i i := by
  rw [P.udiag]
  unfold u
  rw [P.gapSum, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x hx
  obtain ⟨h, hs⟩ := mem_filter.mp (mem_inter.mp hx).1
  rw [inter_eq_right.mpr hs, P.highTwo h]

private theorem matchedOne (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1)
    {x : Pt} (hx : x ∈ P.high) (hn : x ∉ P.iso) :
    (P.high ∩ P.gap x).card = 1 ∧ (P.low ∩ P.gap x).card = 1 := by
  have ha : ¬ P.gap x ⊆ P.low := fun e => hn (mem_filter.mpr ⟨hx,e⟩)
  obtain ⟨y,hy,yl⟩ := not_subset.mp ha
  have hu := h x hx
  have hv := card_pos.mpr (show (P.gap x ∩ P.high).Nonempty from
    ⟨y,mem_inter.mpr ⟨hy, mem_sdiff.mpr ⟨mem_univ _,yl⟩⟩⟩)
  have he : P.gap x ∩ P.high = P.gap x \ P.low := by ext; simp [high]
  have hs := card_inter_add_card_sdiff (P.gap x) P.low
  rw [← he, P.highTwo hx] at hs
  rw [inter_comm, inter_comm P.low]
  omega

theorem psum (h : ∀ i ∈ P.high, (P.gap i ∩ P.high).card ≤ 1) (i) :
    (∑ j ∈ P.low, P.p i j) + P.u i i = (P.high ∩ P.gap i).card := by
  have hu : P.u i i = ∑ x ∈ P.high ∩ P.gap i, if x ∈ P.iso then 1 else 0 := by
    rw [P.udiag, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1
    ext x
    simp [iso, and_assoc, and_comm, and_left_comm]
  unfold p
  rw [sum_comm, hu, ← sum_add_distrib, show (P.high ∩ P.gap i).card = ∑ _x ∈ P.high ∩ P.gap i, 1 by simp]
  apply sum_congr rfl
  intro x hx
  have hx' := (mem_inter.mp hx).1
  simp_rw [inter_right_comm P.high _ (P.gap x)]
  rw [P.gapSum]
  by_cases his : x ∈ P.iso
  · have he : P.high ∩ P.gap x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact (mem_sdiff.mp (mem_inter.mp hy).1).2 ((mem_filter.mp his).2 (mem_inter.mp hy).2)
    simp [he, his]
  simp only [his, ↓reduceIte, add_zero]
  have he (y) (hy : y ∈ P.high ∩ P.gap x) : (P.low ∩ P.gap y).card = 1 := by
    apply (P.matchedOne h (mem_inter.mp hy).1 _).2
    intro hyi
    exact (mem_sdiff.mp hx').2 ((mem_filter.mp hyi).2 ((P.symm_gap y x).mp (mem_inter.mp hy).2))
  rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_one, (P.matchedOne h hx' his).1]
end P58.Design
