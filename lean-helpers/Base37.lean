import Risk42
namespace Cap37
open ExtendPlane Finset
abbrev Pt := Fin 43
abbrev Line := Finset Pt
structure State where
  C : Finset Line
  pack : Pack C
  size : #C = 37
namespace State
variable (P : State)
def V : Line := univ.filter fun i => defect P.C i = 0
def U : Line := univ.filter fun i => defect P.C i = 1
def W : Line := univ.filter fun i => 2 ≤ defect P.C i
def G (i : Pt) := extra P.C i ∩ P.U
def Good : Prop := ∀ i ∈ P.U, ∀ x ∈ P.G i, ∀ y ∈ P.G i, y ∈ extra P.C x
def Bad : Prop := ∀ i ∈ P.U, ∃ j ∈ P.U, i ≠ j ∧ extra P.C i ∩ extra P.C j = ({i,j} : Line)
end State
end Cap37
