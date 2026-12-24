/- Unroll the four-cell counts for small marks. -/
def hit4 (a b c d s : ℕ) (f : ℕ → ℕ → ℤ) : ℤ := match s with
  | 0 => f 0 0
  | 1 => (d : ℤ) * f 0 0 + (c : ℤ) * f 0 1 + (if 1 ≤ b then b * (f 1 0) else 0) +
      (if 1 ≤ a then a * (f 1 1) else 0)
  | 2 => (bin d 2 : ℤ) * f 0 0 + (c : ℤ) * (d : ℤ) * f 0 1 + (bin c 2 : ℤ) * f 0 2 + (if 1 ≤ b then b * ((d : ℤ) * f 1 0 + (c : ℤ) * f 1 1) else 0) + (if 2 ≤ b then bin b 2 * (f 2 0) else 0) +
      (if 1 ≤ a then a * ((d : ℤ) * f 1 1 + (c : ℤ) * f 1 2 + (if 1 ≤ b then b * (f 2 1) else 0)) else 0) +
      (if 2 ≤ a then bin a 2 * (f 2 2) else 0)
  | 3 => (bin d 3 : ℤ) * f 0 0 + (c : ℤ) * (bin d 2 : ℤ) * f 0 1 + (bin c 2 : ℤ) * (d : ℤ) * f 0 2 + (bin c 3 : ℤ) * f 0 3 + (if 1 ≤ b then b * ((bin d 2 : ℤ) * f 1 0 + (c : ℤ) * (d : ℤ) * f 1 1 + (bin c 2 : ℤ) * f 1 2) else 0) + (if 2 ≤ b then bin b 2 * ((d : ℤ) * f 2 0 + (c : ℤ) * f 2 1) else 0) + (if 3 ≤ b then bin b 3 * (f 3 0) else 0) +
      (if 1 ≤ a then a * ((bin d 2 : ℤ) * f 1 1 + (c : ℤ) * (d : ℤ) * f 1 2 + (bin c 2 : ℤ) * f 1 3 + (if 1 ≤ b then b * ((d : ℤ) * f 2 1 + (c : ℤ) * f 2 2) else 0) + (if 2 ≤ b then bin b 2 * (f 3 1) else 0)) else 0) +
      (if 2 ≤ a then bin a 2 * ((d : ℤ) * f 2 2 + (c : ℤ) * f 2 3 + (if 1 ≤ b then b * (f 3 2) else 0)) else 0) +
      (if 3 ≤ a then bin a 3 * (f 3 3) else 0)
  | 4 => (bin d 4 : ℤ) * f 0 0 + (c : ℤ) * (bin d 3 : ℤ) * f 0 1 + (bin c 2 : ℤ) * (bin d 2 : ℤ) * f 0 2 + (bin c 3 : ℤ) * (d : ℤ) * f 0 3 + (bin c 4 : ℤ) * f 0 4 + (if 1 ≤ b then b * ((bin d 3 : ℤ) * f 1 0 + (c : ℤ) * (bin d 2 : ℤ) * f 1 1 + (bin c 2 : ℤ) * (d : ℤ) * f 1 2 + (bin c 3 : ℤ) * f 1 3) else 0) + (if 2 ≤ b then bin b 2 * ((bin d 2 : ℤ) * f 2 0 + (c : ℤ) * (d : ℤ) * f 2 1 + (bin c 2 : ℤ) * f 2 2) else 0) + (if 3 ≤ b then bin b 3 * ((d : ℤ) * f 3 0 + (c : ℤ) * f 3 1) else 0) + (if 4 ≤ b then bin b 4 * (f 4 0) else 0) +
      (if 1 ≤ a then a * ((bin d 3 : ℤ) * f 1 1 + (c : ℤ) * (bin d 2 : ℤ) * f 1 2 + (bin c 2 : ℤ) * (d : ℤ) * f 1 3 + (bin c 3 : ℤ) * f 1 4 + (if 1 ≤ b then b * ((bin d 2 : ℤ) * f 2 1 + (c : ℤ) * (d : ℤ) * f 2 2 + (bin c 2 : ℤ) * f 2 3) else 0) + (if 2 ≤ b then bin b 2 * ((d : ℤ) * f 3 1 + (c : ℤ) * f 3 2) else 0) + (if 3 ≤ b then bin b 3 * (f 4 1) else 0)) else 0) +
      (if 2 ≤ a then bin a 2 * ((bin d 2 : ℤ) * f 2 2 + (c : ℤ) * (d : ℤ) * f 2 3 + (bin c 2 : ℤ) * f 2 4 + (if 1 ≤ b then b * ((d : ℤ) * f 3 2 + (c : ℤ) * f 3 3) else 0) + (if 2 ≤ b then bin b 2 * (f 4 2) else 0)) else 0) +
      (if 3 ≤ a then bin a 3 * ((d : ℤ) * f 3 3 + (c : ℤ) * f 3 4 + (if 1 ≤ b then b * (f 4 3) else 0)) else 0) +
      (if 4 ≤ a then bin a 4 * (f 4 4) else 0)
  | _ => four a b c d s fun i j k _ => f (i+j) (i+k)

lemma hb1 (a : ℕ) : bin a 1 = a := by simp [bin_eq]
lemma hb0 (a : ℕ) : bin a 0 = 1 := by rw [bin]
set_option maxHeartbeats 3000000 in
lemma hit4_eq (a b c d s : ℕ) (f : ℕ → ℕ → ℤ) :
    hit4 a b c d s f = four a b c d s (fun i j k _ => f (i+j) (i+k)) := by
  match s with
  | _+5 => rfl
  | 0 | 1 | 2 | 3 | 4 => simp [hit4, four, roll, oneSum, sigma, hb0, hb1]

def hit (s m a b t : ℕ) (f : ℕ → ℕ → ℤ) :=
  hit4 t (a-t) (b-t) (m+t-a-b) s f

