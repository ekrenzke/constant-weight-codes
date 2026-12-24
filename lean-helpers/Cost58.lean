import Max58
/-! Eliminate high vertices from the quadratic form scaled by 126.
Use 2xy ≤ x²+y² on high-high edges, then complete a square per high vertex.
A high vertex with one low neighbor costs 21x²; with two it costs 18(x+y)².
For bookkeeping we overpay singletons with rent(d) and add the pair correction adjust. -/
open Finset
namespace P58.Design
variable (P : Design)

def rent (d : ℕ) : ℤ := if d = 1 then 37 else if d = 2 then 35 else 21

def adjust (i j : Pt) (x : Pt → ℚ) := (18-(rent (P.d i) : ℚ))*x i^2 + 18*x i*x j

def cost (i : Pt) (x : Pt → ℚ) (L : Finset Pt) := (rent (P.d i) : ℚ)*x i^2 +
    ∑ j ∈ L.erase i, P.adjust i j x

private theorem byHigh (x : Pt → ℚ) (y : ℚ) (L : Finset Pt) (k : ℕ) (hc : L.card + k = 2) :
    252*y*(∑ i ∈ L, x i) - 126*(7-(k : ℚ))*y^2 ≤ ∑ i ∈ L, P.cost i x L := by
  have : L.card = 0 ∨ L.card = 1 ∨ L.card = 2 := by omega
  rcases this with h|h|h
  · have hk : k = 2 := by omega
    rw [card_eq_zero.mp h, hk]; simp; nlinarith [sq_nonneg y]
  · have hk : k = 1 := by omega
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simp [cost,hk,rent]
    split_ifs <;> nlinarith [sq_nonneg (6*y-x i)]
  · have hk : k = 0 := by omega
    obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h
    simp [cost,adjust,hk,hn,hn.symm]
    nlinarith [sq_nonneg (7*y-x i-x j)]

theorem swap_gap (S T : Finset Pt) (f : Pt → Pt → ℚ) :
    ∑ i ∈ S, ∑ j ∈ P.gap i ∩ T, f i j = ∑ j ∈ T, ∑ i ∈ P.gap j ∩ S, f i j := by
  have e (i : Pt) (A : Finset Pt) : P.gap i ∩ A = A.filter (· ∈ P.gap i) := by ext; simp [and_comm]
  simp_rw [e,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [P.symm_gap i j]

theorem highLump (x : Pt → ℚ) (hh : ∀ h ∈ P.high, 7*x h = ∑ j ∈ P.gap h, x j) :
    ∑ i ∈ P.low, 126*x i*(∑ h ∈ P.gap i ∩ P.high, x h) ≤
      ∑ i ∈ P.low, ∑ h ∈ P.gap i ∩ P.high, P.cost i x (P.gap h ∩ P.low) := by
  simp_rw [mul_sum]
  rw [P.swap_gap, P.swap_gap P.low]
  have loc (h) (ha : h ∈ P.high) :
      (∑ i ∈ P.gap h ∩ P.low, 126*x i*x h) +
       (∑ k ∈ P.gap h ∩ P.high, (63*x h^2 - 63*x k^2)) ≤
      ∑ i ∈ P.gap h ∩ P.low, P.cost i x (P.gap h ∩ P.low) := by
    have hc := P.max_card_split h
    rw [P.max_d_zero h ha] at hc
    apply le_trans _ (P.byHigh x (x h) _ _ (by simpa using hc))
    have b : ∑ k ∈ P.gap h ∩ P.high, 126*x h*x k ≤ ∑ k ∈ P.gap h ∩ P.high, (63*x h^2 + 63*x k^2) :=
      sum_le_sum fun k _ => by nlinarith [sq_nonneg (x h-x k)]
    rw [← mul_sum, sum_add_distrib,sum_const,nsmul_eq_mul] at b
    rw [← sum_mul, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have := congrArg (fun y => x h*y) ((hh h ha).trans (P.max_sum_split h x).symm)
    linarith
  have b := sum_le_sum loc
  rw [sum_add_distrib] at b
  have sw := P.swap_gap P.high P.high (fun h k => 63*x h^2 - 63*x k^2)
  simp_rw [sum_sub_distrib] at b sw
  linarith

def countH (i j : Pt) := ((P.gap i ∩ P.high) ∩ P.gap j).card

def miss (i j : Pt) : ℕ := if j ∈ P.gap i then 1 else 0

theorem count_symm (i j : Pt) : P.countH i j = P.countH j i := by
  unfold countH
  congr 1
  ext
  simp [and_comm,and_left_comm]

theorem miss_symm (i j : Pt) : P.miss i j = P.miss j i := by simp [miss,P.symm_gap i j]

theorem cost_sum (i : Pt) (x : Pt → ℚ) :
    ∑ h ∈ P.gap i ∩ P.high, P.cost i x (P.gap h ∩ P.low) =
    ((P.gap i ∩ P.high).card : ℚ)*rent (P.d i)*x i^2 +
      ∑ j ∈ P.low.erase i, (P.countH i j : ℚ)*P.adjust i j x := by
  have f (h) : (P.gap h ∩ P.low).erase i = (P.low.erase i).filter (h ∈ P.gap ·) := by
    ext l
    simp [P.symm_gap h l,and_left_comm,and_comm]
  simp_rw [cost,f,sum_filter]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  congr 1
  · ring
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  unfold countH
  rw [show (P.gap i ∩ P.high).filter (· ∈ P.gap j) = (P.gap i ∩ P.high) ∩ P.gap j by ext; simp [and_assoc]]

theorem miss_sum (i : Pt) (x : Pt → ℚ) :
    ∑ j ∈ P.low.erase i, (P.miss i j : ℚ)*x j = ∑ j ∈ P.gap i ∩ P.low, x j := by
  have f : P.gap i ∩ P.low = (P.low.erase i).filter (· ∈ P.gap i) := by
    ext j
    by_cases h : j = i <;> simp [h,P.max_not_gap,and_comm]
  rw [f,sum_filter]
  simp [miss,ite_mul]
end P58.Design
