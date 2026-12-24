import Cut86
import Bit24
namespace Rook
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace A86

def col (q : List ℕ) (j : ℕ) : ℕ :=
  q.foldr (fun m t => (t <<< 1) ||| ((m >>> j) &&& 1)) 0

def tally (q : List ℕ) (x n : ℕ) : ℕ × ℕ × ℕ :=
  Nat.rec (0,0,0) (fun j p =>
    if (x >>> j) &&& 1 == 0 then p else
      let z := col q j
      (p.1 ||| z, p.2.1 ||| (p.1 &&& z), p.2.2 ||| (p.2.1 &&& z))) n
end A86
open A86

def adj86 (q : List ℕ) (x : ℕ) : ℕ := (2^q.length-1) ^^^ (tally q x 23).2.2

private theorem col_bit (q : List ℕ) (i j : ℕ) (hi : i < q.length) :
    (col q j).testBit i = (q[i]?.getD 0).testBit j := by
  induction q generalizing i with
  | nil => simp at hi
  | cons x q ih =>
    change (((col q j) <<< 1) ||| ((x >>> j) &&& 1)).testBit _ = _
    rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.testBit_shiftLeft]
      simp [ih i (by simpa using hi),show Nat.testBit 1 (i+1) = false by rw [Nat.testBit_succ]; simp]

private theorem nonzeroBit (x j : ℕ) (h : ((x >>> j) &&& 1 == 0) = false) : x.testBit j := by
  by_contra! hn
  have e : (x >>> j) &&& 1 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_shiftRight]
    cases i with
    | zero => simp [hn]
    | succ i => simp [show Nat.testBit 1 (i+1) = false by rw [Nat.testBit_succ]; simp]
  simp [e] at h

private theorem boundTally (q : List ℕ) (x i n : ℕ) (hi : i < q.length) :
    let z := x &&& (q[i]?.getD 0)
    let c := ((range n).filter (fun j => z.testBit j)).card
    let p := tally q x n
    (p.1.testBit i → 1 ≤ c) ∧ (p.2.1.testBit i → 2 ≤ c) ∧ (p.2.2.testBit i → 3 ≤ c) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    let z := x &&& (q[i]?.getD 0)
    let c := ((range n).filter (fun j => z.testBit j)).card
    let d := ((range (n+1)).filter (fun j => z.testBit j)).card
    have le : c ≤ d := card_le_card (filter_subset_filter _ (range_mono (by omega)))
    have gt (h : z.testBit n) : c < d := by
      dsimp [c,d]
      rw [range_add_one,filter_insert]
      simp [h]
    let p := tally q x n
    change (p.1.testBit i → 1 ≤ c) ∧ (p.2.1.testBit i → 2 ≤ c) ∧ (p.2.2.testBit i → 3 ≤ c) at ih
    let r := tally q x (n+1)
    change (r.1.testBit i → 1 ≤ d) ∧ (r.2.1.testBit i → 2 ≤ d) ∧ (r.2.2.testBit i → 3 ≤ d)
    have er : r = (if (x >>> n) &&& 1 == 0 then p else
        (p.1 ||| col q n, p.2.1 ||| (p.1 &&& col q n), p.2.2 ||| (p.2.1 &&& col q n))) := rfl
    rw [er]
    split
    · exact ⟨fun h => (ih.1 h).trans le,fun h => (ih.2.1 h).trans le,fun h => (ih.2.2 h).trans le⟩
    · rename_i h
      have aux (hy : (col q n).testBit i) : c < d := by
        apply gt
        rw [col_bit _ _ _ hi] at hy
        simp [z,Nat.testBit_and,hy,nonzeroBit x n (by simpa using h)]
      simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
      exact ⟨fun h => h.elim (fun t => (ih.1 t).trans le) (fun t => by have := aux t; omega),
        fun h => h.elim (fun t => (ih.2.1 t).trans le) (fun t => Nat.succ_le_of_lt (lt_of_le_of_lt (ih.1 t.1) (aux t.2))),
        fun h => h.elim (fun t => (ih.2.2 t).trans le) (fun t => Nat.succ_le_of_lt (lt_of_le_of_lt (ih.2.1 t.1) (aux t.2)))⟩

theorem adj86_bit (q : List ℕ) (x i : ℕ) (hi : i < q.length)
    (h : clash86 x (q[i]?.getD 0) = false) : (adj86 q x).testBit i := by
  have no : (tally q x 23).2.2.testBit i = false := by
    by_contra! h1
    have c := (boundTally q x i 23 hi).2.2 (by simpa using h1)
    have ne := trim_nonzero 2 _ _ (fun j hj => (mem_filter.mp hj).2) c
    exact ne (by simpa [clash86] using! h)
  simp [adj86,Nat.testBit_xor,no,hi]
#print axioms adj86_bit
end Rook
