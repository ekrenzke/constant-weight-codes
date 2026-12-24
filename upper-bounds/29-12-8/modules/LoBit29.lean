import Mathlib
namespace K8
set_option maxHeartbeats 1000000
def remove (m i : ℕ) := m ^^^ (m &&& (2^i))
theorem remove_bit (m i j : ℕ) : (remove m i).testBit j = true ↔ m.testBit j = true ∧ i ≠ j := by
  simp [remove,Nat.testBit_xor,Nat.testBit_and]; cases m.testBit j <;> simp [Nat.testBit_two_pow]

def del (s : Nat) := Nat.land s (Nat.sub s 1)
def low24 (s : Nat) := Nat.xor s (del s)
theorem low_eq (x : ℕ) (hx : x ≠ 0) : ∃ i : ℕ, low24 x = 2^i := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
  have bit (q j : ℕ) : (2*q).testBit j = (decide (1 ≤ j) && q.testBit (j-1)) := by
    rw [show 2*q = 2^1*q from rfl,Nat.testBit_two_pow_mul]
  have even (q : ℕ) (hq : q > 0) : low24 (2*q) = 2 * low24 q := by
    have eq : 2*q-1 = 2^1*(q-1)+1 := by omega
    apply Nat.eq_of_testBit_eq; intro j
    change ((2*q ^^^ (2*q &&& (2*q-1)))).testBit j = _
    rw [eq, Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (by decide)]
    rw [show 2*q = 2^1*q by simp, show 2 * low24 q = 2^1 * low24 q by simp]
    cases j <;> simp [bit,show low24 q = q ^^^ (q &&& (q-1)) from rfl,Nat.testBit_xor,Nat.testBit_and]
  let q := x/2
  by_cases hq : x = 2*q
  · obtain ⟨i,hi⟩ := ih q (by omega) (by omega)
    exact ⟨i+1, by rw [hq,even q (by omega),hi,pow_succ',]⟩
  have hq' : x = 2^1*q+1 := by dsimp [q] at *; omega
  refine ⟨0, ?_⟩
  rw [hq']
  apply Nat.eq_of_testBit_eq; intro j
  change ((_ ^^^ ((_ : Nat) &&& (2^1*q+1-1))) : Nat).testBit j = _
  rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (by decide)]
  cases j <;> simp [bit]
  rw [← Bool.not_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero]; omega


theorem low_aux {x i : ℕ} (h : low24 x = 2^i) :
    x &&& 2^i = 2^i ∧ del x = remove x i := by
  have eq : x &&& low24 x = low24 x := by
    apply Nat.eq_of_testBit_eq; intro j
    change (x &&& (x ^^^ (x &&& (x-1)))).testBit j = (x ^^^ (x &&& (x-1))).testBit j
    simp only [Nat.testBit_and,Nat.testBit_xor]; cases x.testBit j <;> simp
  rw [h] at eq
  refine ⟨eq,?_⟩
  rw [remove,eq,←h]; change del x = x ^^^ (x ^^^ del x)
  simp

def lowIdx (s : Nat) := Nat.log2 (low24 s)
theorem del_bit {s : Nat} (hs : s ≠ 0) (j : Nat) : (del s).testBit j = true ↔ s.testBit j = true ∧ lowIdx s ≠ j := by
  obtain ⟨i,h⟩ := low_eq s hs
  rw [(low_aux h).2,remove_bit,lowIdx,h,Nat.log2_two_pow]
end K8
