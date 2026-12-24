import CWBounds
open Finset
namespace P33
abbrev Pt := Fin 33
abbrev Row := Fin 32
structure Design where
  R : Row → Finset Pt
  T : Pt → Finset Row
  inc : ∀ x y, y ∈ R x ↔ x ∈ T y
  row : ∀ x, (R x).card = 6
  col : ∀ y, (T y).card ≤ 6
  lin : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1
  dualLin : ∀ x y, x ≠ y → (T x ∩ T y).card ≤ 1
namespace Design
variable (P : Design)
def gap (i : Pt) := univ.filter (fun j => i ≠ j ∧ Disjoint (P.T i) (P.T j))
def d (i : Pt) := 6 - (P.T i).card
def low := univ.filter (fun i => 0 < P.d i)
def high := univ \ P.low
def pure := univ.filter (fun X => P.R X ⊆ P.high)
def away (X : Row) := univ.filter (fun Y => Disjoint (P.R X) (P.R Y))
end Design
end P33
