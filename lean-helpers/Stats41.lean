import Reduce41
open Finset
namespace P41.Design
variable (P : Design)

def H (i : Pt) := if (P.T i).card = 6 then 1 else 0
def D (i : Pt) := 5 - (P.T i).card

theorem balance (i : Pt) : (P.T i).card + P.D i = 5 + P.H i := by
  have := P.col i
  unfold H D; split <;> omega

theorem total : ∑ i, P.D i = (∑ i, P.H i) + 2 := by
  have h : ∑ i, (P.T i).card = ∑ x, (P.R x).card := by
    have hf i : P.T i = univ.filter fun x => i ∈ P.R x := by ext; simp [P.inc]
    simp_rw [hf, card_filter]
    rw [sum_comm]; simp
  simp [P.row, Row] at h
  have e := sum_congr (s₁ := univ) rfl (fun i _ => P.balance i)
  rw [sum_add_distrib, sum_add_distrib, h] at e
  rw [sum_const,smul_eq_mul,card_univ,show Fintype.card Pt = 41 by simp [Pt]] at e
  omega

theorem weighted (f : Pt → ℕ) (S : Finset Row) :
    ∑ x ∈ S, ∑ i ∈ P.R x, f i = ∑ i, (S ∩ P.T i).card * f i := by
  have e (x) : P.R x = univ.filter fun i => x ∈ P.T i := by ext; simp [P.inc]
  have h (i) : S ∩ P.T i = S.filter fun x => x ∈ P.T i := by ext; simp
  simp_rw [e, sum_filter, h, card_filter, sum_mul]
  rw [sum_comm]; simp [ite_mul]

/-- Sum of deficits on each block is at least its number of heavy points.
If another block is disjoint, the inequality is strict. -/
theorem local_bound (x) (U : Finset Row) (hx : x ∈ U)
    (ha : ∀ y ∉ U, Disjoint (P.R x) (P.R y)) :
    ∑ i ∈ P.R x, P.H i + 29 ≤ U.card + ∑ i ∈ P.R x, P.D i := by
  let F (i) := (P.T i).erase x
  have hd : (↑(P.R x) : Set Pt).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro y hya hyb
    exact (mem_erase.mp hya).1 (card_le_one.mp (P.dualLin i j hij) _ (mem_inter.mpr
      ⟨(mem_erase.mp hya).2, (mem_erase.mp hyb).2⟩) _
      (mem_inter.mpr ⟨(P.inc x i).mp hi, (P.inc x j).mp hj⟩))
  have sub : (P.R x).biUnion F ⊆ U.erase x := by
    intro y hy
    obtain ⟨i,hi,hy'⟩ := mem_biUnion.mp hy
    obtain ⟨hne,hm⟩ := mem_erase.mp hy'
    exact mem_erase.mpr ⟨hne, by
      by_contra h; exact disjoint_left.mp (ha y h) hi ((P.inc y i).mpr hm)⟩
  have hc (i) (hi : i ∈ P.R x) : (F i).card + 1 + P.D i = 5 + P.H i := by
    rw [show F i = (P.T i).erase x from rfl, card_erase_add_one ((P.inc x i).mp hi), P.balance]
  have hl := card_le_card sub
  rw [card_biUnion hd,card_erase_of_mem hx] at hl
  have e := sum_congr rfl hc
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, sum_const, P.row] at e
  have := card_pos.mpr (show U.Nonempty from ⟨_,hx⟩)
  simp only [smul_eq_mul] at e
  omega

theorem loc (x) : ∑ i ∈ P.R x, P.H i ≤ ∑ i ∈ P.R x, P.D i := by
  have := P.local_bound x univ (mem_univ _) (by simp)
  simp [Row] at this
  omega

theorem global_bound : ∑ i, P.H i ≤ 4 := by
  have h := sum_le_sum (s := univ) (fun x _ => P.loc x)
  rw [P.weighted, P.weighted] at h
  simp only [univ_inter] at h
  have hd (i) : (P.T i).card * P.D i ≤ 4 * P.D i := by
    by_cases h : (P.T i).card ≤ 4
    · exact Nat.mul_le_mul_right _ h
    · simp [D, Nat.sub_eq_zero_of_le (show 5 ≤ (P.T i).card by omega)]
  have hh (i) : (P.T i).card * P.H i = 6 * P.H i := by
    unfold H; split <;> simp_all only [mul_zero,mul_one]
  have he := h.trans (sum_le_sum (fun i _ => hd i))
  simp_rw [hh, ← mul_sum, P.total] at he
  omega

theorem axis (i) (hi : (P.T i).card = 6) :
    ∑ x ∈ P.T i, ∑ j ∈ P.R x, P.D j ≤ 6 := by
  rw [P.weighted]
  have h (j) : (P.T i ∩ P.T j).card * P.D j ≤ P.D j := by
    by_cases he : i = j
    · subst j; simp [D,hi]
    · simpa using Nat.mul_le_mul_right (P.D j) (P.dualLin i j he)
  apply le_trans (sum_le_sum (fun j _ => h j))
  rw [P.total]; have := P.global_bound; omega

theorem through (i) (hi : (P.T i).card = 6) (x) (hx : x ∈ P.T i) :
    ∑ j ∈ P.R x, P.D j = 1 ∧ ∑ j ∈ P.R x, P.H j = 1 := by
  have hh (y) (hy : y ∈ P.T i) : 1 ≤ ∑ j ∈ P.R y, P.H j := by
    have h := single_le_sum (f := P.H) (fun _ _ => Nat.zero_le _) ((P.inc y i).mpr hy)
    rwa [show P.H i = 1 by simp [H,hi]] at h
  have hl := sum_le_sum (s := (P.T i).erase x) (fun y hy => (hh y (mem_erase.mp hy).2).trans (P.loc y))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hi] at hl
  have hu := P.axis i hi
  rw [← add_sum_erase _ _ hx] at hu
  have := P.loc x
  have := hh x hx
  omega
end P41.Design
