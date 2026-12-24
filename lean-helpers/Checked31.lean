import Mathlib
namespace Cap31.Cover
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def pack (L : List ℕ) := L.foldr (fun x y => (y <<< 1024) ||| x) (0:ℕ)
def atM (n i : ℕ) := (n >>> (i*1024)) &&& (2^1024-1)

def run (cols compat : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
 | 0, _, _, _, _ => false
 | f+1, z, a, b, r =>
   if r == 0 then true else
   if r == 2^1024 then
     let c := z &&& 511
     let h := atM (pack cols) c
     c < 300 && b &&& h == 0 && run cols compat f (z >>> 9) a b (a &&& h)
   else
     let i := z &&& 1023
     let n := (z >>> 10) &&& 4194303
     let t := z >>> 32
     run cols compat f (t &&& ((1 <<< n) - 1)) (a &&& atM (pack compat) i) (b ||| (1 <<< i)) (2^1024) &&
     run cols compat f (t >>> n) a b (r ^^^ (1 <<< i))

def check (cols compat : List ℕ) (z : ℕ) := run cols compat 300 z (2^1024 - 1) 0 (2^1024)
theorem hasBit (L : List ℕ) (i j : ℕ) (h : (L.getD i 0).testBit j = true) :
    (pack L).testBit (i*1024+j) = true := by
  induction L generalizing i with
  | nil => cases i <;> simp [List.getD] at h
  | cons x xs ih =>
    change ((pack xs <<< 1024) ||| x).testBit _ = true
    rw [Nat.testBit_or]
    cases i with
    | zero => change x.testBit j = true at h; simp [h]
    | succ i =>
      have hz := ih i h
      rw [Nat.testBit_shiftLeft]
      have le : 1024 ≤ (i+1)*1024+j := by omega
      rw [show (i+1)*1024+j-1024 = i*1024+j by omega,hz]
      simp [le]

theorem hasAtM (L : List ℕ) (i j : ℕ) (hj : j < 1024) (h : (L.getD i 0).testBit j = true) :
    (atM (pack L) i).testBit j = true := by
  simp only [atM,Nat.testBit_and,Nat.testBit_shiftRight]
  simp [hasBit L i j h,hj]
open Finset

theorem unsat (C A : List ℕ) (Y : Finset ℕ)
    (small : ∀ i ∈ Y, i < 1024)
    (hit : ∀ c < 300, ∃ i ∈ Y, (C.getD c 0).testBit i = true)
    (ok : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → (A.getD i 0).testBit j = true)
    (f z a b r : ℕ) (ab : ∀ i ∈ Y, a.testBit i = true ∨ b.testBit i = true)
    (hr : r = 2^1024 ∨ ∃ i ∈ Y, r.testBit i = true)
    (h : run C A f z a b r = true) : False := by
  induction f generalizing z a b r with
  | zero => simp [run] at h
  | succ f ih =>
    have ne : r ≠ 0 := by rintro rfl; simp at hr; exact (by decide : (0:ℕ) ≠ 2^1024) hr
    rw [run, ite_eq_right (by simpa)] at h
    split at h
    · let c := z &&& 511
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      obtain ⟨i,hi,hc⟩ := hit c h.1.1
      have hb := congrArg (fun m : ℕ => m.testBit i) h.1.2
      dsimp [c] at hc
      replace hc := hasAtM C _ _ (small i hi) hc
      simp only [Nat.testBit_and,hc,Bool.and_true,Nat.zero_testBit] at hb
      have ha := (ab i hi).resolve_right (by simp [hb])
      apply ih _ _ _ _ ab _ h.2
      exact Or.inr ⟨i,hi,by rw [Nat.testBit_and,ha,hc]; rfl⟩
    · rename_i hn
      let i := z &&& 1023
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      by_cases hi : i ∈ Y
      · refine ih _ _ _ _ ?_ (Or.inl rfl) h1
        intro j hj
        by_cases he : i = j
        · right; rw [Nat.testBit_or,Nat.testBit_shiftLeft]; simp [he,i] at *
        rcases ab j hj with ha|hb
        · left; rw [Nat.testBit_and, ha, hasAtM A _ _ (small j hj) (ok i hi j hj he)]; rfl
        · right; simp [Nat.testBit_or,hb]
      · obtain ⟨j,hj,hrj⟩ := hr.resolve_left (by simpa using hn)
        have ne : i ≠ j := by rintro rfl; contradiction
        apply ih _ _ _ _ ab _ h2
        refine Or.inr ⟨j,hj,?_⟩
        rw [Nat.testBit_xor,hrj, Nat.shiftLeft_eq,one_mul]
        simp [ne,i] at *

theorem sound (C A : List ℕ) (Y : Finset ℕ)
    (small : ∀ i ∈ Y, i < 1024)
    (hit : ∀ c < 300, ∃ i ∈ Y, (C.getD c 0).testBit i = true)
    (ok : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → (A.getD i 0).testBit j = true)
    (z : ℕ) (h : check C A z = true) : False := by
  apply unsat C A Y small hit ok 300 z _ _ _ _ (Or.inl rfl) h
  exact fun i hi => Or.inl (by simpa using small i hi)
end Cap31.Cover
#print axioms Cap31.Cover.sound
