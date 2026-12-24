import Mathlib

-- Gauss
namespace Rook
open Finset
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

def piv : (k : ℕ) → (Fin k → Fin k → ℤ) → Bool
| 0, _ => true
| n+1, M => (M 0 0 != 0) && piv n (fun i j => M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ)

variable {k : ℕ}
def H (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) (i : Fin k) := 1+4*d i-∑ j, G i j
def N (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) (i j : Fin k) : ℤ :=
  ((if i = j then 16-4*(d i : ℤ)-H d G i else 0)-4*G i j) * (26-k) + (4+H d G i : ℤ)*(4+H d G j : ℤ)

def nice (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) :=
 k ≤ 4 ∧ ∀ i, H d G i + 1 ≥ 4*d i ∧ (2 ≤ d i → H d G i ≥ 8) ∧ (k = 4 → 2 ≤ d i → H d G i ≥ 9)

def test (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) : Prop :=
 (∑ i, d i) = 5 → (∑ i, ∑ j, G i j) + 2 = 2*k → piv k (N d G) = true ∨ nice d G
instance (d : Fin k → ℕ) (G : Fin k → Fin k → ℕ) : Decidable (test d G) := by unfold test nice; infer_instance
lemma check5 : ∀ (b0 b1 b2 b3 b4 : Fin 1) (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : Fin 2), test (k:=5)
  ![b0.val + 1, b1.val + 1, b2.val + 1, b3.val + 1, b4.val + 1]
  ![![0, a01.val, a02.val, a03.val, a04.val],
    ![a01.val, 0, a12.val, a13.val, a14.val],
    ![a02.val, a12.val, 0, a23.val, a24.val],
    ![a03.val, a13.val, a23.val, 0, a34.val],
    ![a04.val, a14.val, a24.val, a34.val, 0]] := by decide +kernel
lemma check4 : ∀ (b0 b1 b2 b3 : Fin 2) (a01 a02 a03 a12 a13 a23 : Fin 2), test (k:=4)
  ![b0.val + 1, b1.val + 1, b2.val + 1, b3.val + 1]
  ![![0, a01.val, a02.val, a03.val],
    ![a01.val, 0, a12.val, a13.val],
    ![a02.val, a12.val, 0, a23.val],
    ![a03.val, a13.val, a23.val, 0]] := by decide +kernel
lemma check3 : ∀ (b0 b1 b2 : Fin 3) (a01 a02 a12 : Fin 2), test (k:=3)
  ![b0.val + 1, b1.val + 1, b2.val + 1]
  ![![0, a01.val, a02.val],
    ![a01.val, 0, a12.val],
    ![a02.val, a12.val, 0]] := by decide +kernel
end Rook
