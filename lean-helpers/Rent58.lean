import Cost58
/-! Redistribute diagonal mass among pairs via allot. For each pair, cert
checks the resulting 2×2 block is PSD by exact integer arithmetic. The
budget lemma shows that each low vertex retains positive diagonal mass.
The most delicate case is a vertex of deficit 1 opposite one of deficit
3 (bigPay): extra allotment if many high neighbors in common is financed
by savings from low pairs outside the gap. -/
open Finset
namespace P58.Design
variable (P : Design)

def allot (m i j g t : ℕ) : ℤ :=
  if i = 1 then
    if j = 1 then if m = 7 ∨ g = 1 then 68 else 21
    else if j = 2 then if m = 7 then 103 else 119
    else 170 + (if g = 1 then 47*((t-4 : ℕ) : ℤ) else 0)
  else if i = 2 then
    if j = 1 then if m = 7 then 25 else 17
    else 84
  else 41

def charge (m i j g t : ℕ) : ℤ :=
  allot m i j g t + rent i*g + (rent i-18)*t

def crossTerm (i j g t : ℕ) : ℤ := 21*(i : ℤ)*j - 126*g - 18*t

def diagLeft (i : ℕ) : ℤ := 126*(7-(i : ℤ)) + 21*i*i - rent i*(2+7*i)

set_option maxHeartbeats 1000000 in
private theorem cert : ∀ m : Fin 2, ∀ i j : Fin 3, ∀ g : Fin 2, ∀ t : Fin 17,
    let a := i.val+1; let b := j.val+1; let n := m.val+6
    n+a+b ≤ 10 → t.val+g.val ≤ 2+7*a → t.val+g.val ≤ 2+7*b →
    0 < charge n a b g t ∧ crossTerm a b g t ^ 2 ≤ charge n a b g t * charge n b a g t := by
  decide +kernel

variable {P}
theorem rentSum (P : Design) : ∑ i ∈ P.low, P.d i = 8 := by
  rw [← P.sum_d]
  exact sum_subset (subset_univ _) fun i _ h => by simpa [low] using h

theorem rentPos {i} (hi : i ∈ P.low) : 1 ≤ P.d i := (mem_filter.mp hi).2

theorem peerSum {i} (hi : i ∈ P.low) :
    ∑ j ∈ P.low.erase i, (P.d j - 1) = 9 - (P.low.card + P.d i) ∧ P.low.card + P.d i ≤ 9 := by
  have h := add_sum_erase P.low P.d hi
  rw [P.rentSum] at h
  have e := sum_congr (s₁ := P.low.erase i) rfl (fun j hj => Nat.sub_add_cancel (rentPos (mem_erase.mp hj).2))
  rw [sum_add_distrib,sum_const,card_erase_of_mem hi,smul_eq_mul,mul_one] at e
  have := card_pos.mpr ⟨i,hi⟩
  omega

theorem peerBound {i j} (hi : i ∈ P.low) (hj : j ∈ P.low.erase i) :
    P.low.card + P.d i + P.d j ≤ 10 := by
  have e := single_le_sum (f := fun l => P.d l - 1) (fun l _ => Nat.zero_le _) hj
  obtain ⟨h,b⟩ := peerSum hi
  omega

theorem countH_le (P : Design) (i j : Pt) : P.countH i j ≤ (P.gap i ∩ P.high).card :=
  card_le_card inter_subset_left

theorem countH_bound {i j} (hj : j ∈ P.low) : P.countH i j + P.miss i j ≤ 2 + 7*P.d i := by
  have := P.countH_le i j
  rw [← P.max_card_split]
  unfold miss
  split
  · next h => have : 0 < (P.gap i ∩ P.low).card := card_pos.mpr ⟨j,mem_inter.mpr ⟨h,hj⟩⟩; omega
  · omega

def pay (P : Design) (i j : Pt) := allot P.low.card (P.d i) (P.d j) (P.miss i j) (P.countH i j)

def item (P : Design) (x : Pt → ℚ) (i j : Pt) :=
  (charge P.low.card (P.d i) (P.d j) (P.miss i j) (P.countH i j) : ℚ) * x i ^ 2 +
    (crossTerm (P.d i) (P.d j) (P.miss i j) (P.countH i j) : ℚ) * x i * x j

private theorem square (a b c : ℤ) (x y : ℚ) (h : 0 < a ∧ c^2 ≤ a*b) :
    0 ≤ ((a : ℚ)*x^2 + c*x*y) + (b*y^2+c*y*x) := by
  obtain ⟨h,k⟩ := h
  qify at h k
  apply nonneg_of_mul_nonneg_right _ h
  nlinarith [sq_nonneg ((a : ℚ)*x + c*y), mul_le_mul_of_nonneg_right k (sq_nonneg y)]

theorem item_nonneg (hm : 6 ≤ P.low.card) (hm' : P.low.card ≤ 7) (x : Pt → ℚ)
    {i j} (hi : i ∈ P.low) (hj : j ∈ P.low.erase i) : 0 ≤ P.item x i j + P.item x j i := by
  have p := rentPos hi
  have q := rentPos (mem_erase.mp hj).2
  have b := peerBound hi hj
  have l := countH_bound (i := i) (mem_erase.mp hj).2
  have r := countH_bound (i := j) hi
  rw [P.count_symm j i,P.miss_symm j i] at r
  have g : P.miss i j ≤ 1 := by unfold miss; split <;> omega
  have k := cert ⟨P.low.card-6,by omega⟩ ⟨P.d i-1,by omega⟩ ⟨P.d j-1,by omega⟩
    ⟨P.miss i j,by omega⟩ ⟨P.countH i j,by omega⟩
  dsimp only at k
  rw [Nat.sub_add_cancel hm,Nat.sub_add_cancel p,Nat.sub_add_cancel q] at k
  unfold item
  rw [P.count_symm j i,P.miss_symm j i,show crossTerm (P.d j) (P.d i) (P.miss i j) (P.countH i j) =
    crossTerm (P.d i) (P.d j) (P.miss i j) (P.countH i j) by unfold crossTerm; ring]
  exact square _ _ _ _ _ (k b l r)

theorem sumMiss (P : Design) (i : Pt) :
    ∑ j ∈ P.low.erase i, (P.miss i j : ℤ) = (P.gap i ∩ P.low).card := by
  have t := P.miss_sum i (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at t
  exact_mod_cast t

private theorem bigPay {i j} (hi : i ∈ P.low) (hj : j ∈ P.low.erase i) (di : P.d i = 1)
    (dj : P.d j = 3) (hm : P.low.card = 6) : ∑ k ∈ P.low.erase i, P.pay i k < 444 := by
  let S := P.low.erase i
  have hc : S.card = 5 := by simp [S,hi,hm]
  have u (k) (hk : k ∈ S.erase j) : P.pay i k ≤ 21 + 47*(P.miss i k : ℤ) := by
    have h := (peerSum hi).1
    rw [← add_sum_erase _ _ hj, dj, di, hm] at h
    have z := single_le_sum (f := fun l => P.d l - 1) (fun l _ => Nat.zero_le _) hk
    have p := rentPos (mem_erase.mp (mem_erase.mp hk).2).2
    unfold S at z
    have dk : P.d k = 1 := by omega
    simp [pay,allot,di,dk,hm,miss]; split <;> norm_num
  have s := sum_le_sum u
  rw [sum_add_distrib, sum_const, ← mul_sum, nsmul_eq_mul, card_erase_of_mem hj,hc] at s
  have t := P.sumMiss i
  rw [← add_sum_erase _ _ hj] at t ⊢
  have r := P.max_card_split i
  rw [di] at r
  have b := P.countH_le i j
  change P.pay i j + (∑ k ∈ S.erase j, P.pay i k) < 444
  change (P.miss i j : ℤ) + (∑ k ∈ S.erase j, (P.miss i k : ℤ)) = _ at t
  have w : P.pay i j = 170 + (if P.miss i j = 1 then 47*((P.countH i j - 4 : ℕ) : ℤ) else 0) := by simp [pay,allot,di,dj]
  have n : 0 ≤ ∑ k ∈ S.erase j, (P.miss i k : ℤ) := sum_nonneg fun _ _ => by positivity
  have n2 : ∑ k ∈ S.erase j, (P.miss i k : ℤ) ≤ 4 := by
    have e := sum_le_card_nsmul (S.erase j) (fun k => (P.miss i k : ℤ)) 1 (fun k _ => by simp [miss]; split <;> norm_num)
    rw [card_erase_of_mem (show j ∈ S from hj),hc] at e; simpa using e
  rw [w]; split <;> omega

theorem budget {i} (hi : i ∈ P.low) (hm : 6 ≤ P.low.card) (hm' : P.low.card ≤ 7) :
    ∑ j ∈ P.low.erase i, P.pay i j < diagLeft (P.d i) := by
  have helper (a b : ℤ) (h : a*((P.low.card - 1 : ℕ) : ℤ)+b*((9-(P.low.card + P.d i) : ℕ) : ℤ) < diagLeft (P.d i))
      (z : ∀ j ∈ P.low.erase i, P.pay i j ≤ a+b*((P.d j - 1 : ℕ) : ℤ)) :
      ∑ j ∈ P.low.erase i, P.pay i j < diagLeft (P.d i) := by
    have t := sum_le_sum z
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hi,← mul_sum,← Nat.cast_sum,(peerSum hi).1,mul_comm _ a] at t
    exact t.trans_lt h
  have lo := rentPos hi
  have up := (peerSum hi).2
  by_cases hz : ∃ j ∈ P.low.erase i, P.d j = 3
  · obtain ⟨j,hj,dj⟩ := hz
    have := peerBound hi hj
    have di : P.d i = 1 := by omega
    rw [di]; exact bigPay hi hj di dj (by omega)
  push Not at hz
  have cases : (P.low.card = 6 ∧ P.d i = 1) ∨ (P.low.card = 6 ∧ P.d i = 2) ∨
      (P.low.card = 6 ∧ P.d i = 3) ∨ (P.low.card = 7 ∧ P.d i = 1) ∨ (P.low.card = 7 ∧ P.d i = 2) := by omega
  rcases cases with ⟨m,d⟩|⟨m,d⟩|⟨m,d⟩|⟨m,d⟩|⟨m,d⟩
  · refine helper 68 51 (by rw [m,d]; decide) ?_
    intro j hj
    have := peerBound hi hj
    have := hz j hj
    have := rentPos (mem_erase.mp hj).2
    simp [pay,allot,m,d]; split_ifs <;> omega
  · refine helper 17 67 (by rw [m,d]; decide) ?_
    intro j hj
    have := peerBound hi hj
    have := hz j hj
    have := rentPos (mem_erase.mp hj).2
    simp [pay,allot,m,d]; split_ifs <;> omega
  · refine helper 41 0 (by rw [m,d]; decide) ?_
    intro j hj
    have := peerBound hi hj
    have := hz j hj
    have := rentPos (mem_erase.mp hj).2
    simp [pay,allot,d]
  · refine helper 68 35 (by rw [m,d]; decide) ?_
    intro j hj
    have := peerBound hi hj
    have := hz j hj
    have := rentPos (mem_erase.mp hj).2
    simp [pay,allot,m,d]; split_ifs <;> omega
  · refine helper 25 0 (by rw [m,d]; decide) ?_
    intro j hj
    have := peerBound hi hj
    have := hz j hj
    have := rentPos (mem_erase.mp hj).2
    simp [pay,allot,m,d]; split_ifs <;> omega
end P58.Design
