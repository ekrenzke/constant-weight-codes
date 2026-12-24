import CandDefs24
namespace Rook
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Prep24

def row (x : ℕ) (L : List ℕ) : ℕ := L.foldr (fun y z =>
  let a := x &&& y
  (z <<< 1) ||| (if a &&& (a-1) == 0 then 1 else 0)) 0

def rows (L T : List ℕ) := L.foldr (fun x z => (z <<< 320) ||| row x T) (0:ℕ)

theorem row_bit (x : ℕ) (L : List ℕ) (j : ℕ) (hj : j < L.length)
    (h : let a := x &&& L[j]?.getD 0; a &&& (a-1) = 0) : (row x L).testBit j := by
  induction L generalizing j with
  | nil => simp at hj
  | cons y L ih =>
    change (((row x L) <<< 1) ||| (if (x &&& y) &&& ((x &&& y)-1) == 0 then 1 else 0)).testBit _ = true
    rw [Nat.testBit_or]
    cases j with
    | zero => simp at h; simp [h]
    | succ j =>
      have hz := ih j (by simpa using hj) h
      rw [Nat.testBit_shiftLeft]
      simp [hz]

theorem rows_bit (L T : List ℕ) (i j : ℕ) (hi : i < L.length) (hj : j < T.length)
    (h : let a := L[i]?.getD 0 &&& T[j]?.getD 0; a &&& (a-1) = 0) : (rows L T).testBit (i*320+j) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    change (((rows L T) <<< 320) ||| row x T).testBit _ = true
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [row_bit x T j hj h]
    | succ i =>
      have hz := ih i (by simpa using hi) h
      rw [Nat.testBit_shiftLeft]
      have le : 320 ≤ (i+1)*320+j := by omega
      rw [show (i+1)*320+j-320 = i*320+j by omega,hz]
      simp [le]
end Prep24

def packed24 (k : Fin 3) : Nat := Prep24.rows (cand24 k) (cand24 k)

theorem adj24 (k : Fin 3) (i j : Nat) (hi : i < (cand24 k).length) (hj : j < (cand24 k).length)
    (h : let a := ((cand24 k)[i]?.getD 0) &&& ((cand24 k)[j]?.getD 0); a &&& (a-1) = 0) :
    ((packed24 k >>> (i*320)) &&& (2^320-1)).testBit j := by
  have small : (cand24 k).length ≤ 320 := by fin_cases k <;> decide +kernel
  have hj' := lt_of_lt_of_le hj small
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,packed24]
  simp [Prep24.rows_bit _ _ i j hi hj h,hj']
#print axioms adj24
end Rook
