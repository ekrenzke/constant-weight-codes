import CWBounds
open Finset
namespace P58
abbrev Pt := Fin 59
abbrev Row := Fin 58
structure Design where
  R : Row → Finset Pt
  T : Pt → Finset Row
  inc : ∀ x y, y ∈ R x ↔ x ∈ T y
  row : ∀ x, (R x).card = 8
  col : ∀ y, (T y).card ≤ 8
  lin : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1
  dualLin : ∀ x y, x ≠ y → (T x ∩ T y).card ≤ 1
namespace Design
variable (P : Design)
def gap (i : Pt) := univ.filter (fun j => i ≠ j ∧ Disjoint (P.T i) (P.T j))
def d (i : Pt) := 8 - (P.T i).card
def low := univ.filter (fun i => 0 < P.d i)
def high := univ \ P.low
def iso := P.high.filter (fun i => P.gap i ⊆ P.low)
def M : Matrix Pt Pt ℚ := Matrix.of (fun i j => (if i = j then 7 - (P.d i : ℚ) else if j ∈ P.gap i then -1 else 0) + (P.d i : ℚ)*P.d j/6)
end Design
end P58
