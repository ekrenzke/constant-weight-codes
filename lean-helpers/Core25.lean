import CWBounds
open Finset
namespace Shell25
abbrev Pt := Fin 25
abbrev W := Finset Pt
abbrev Fam := Finset W
def layer (n : ℕ) : Fam := (univ : W).powersetCard n
def holes (C : Fam) := (layer 10).filter fun B => ∀ X ∈ C, (B ∩ X).card ≤ 8
def mids (C : Fam) := (layer 11).filter fun S => ∀ X ∈ C, ¬ X ⊆ S
def tops (C : Fam) := (layer 12).filter fun U => ∃ X ∈ C, X ⊆ U
def t (C : Fam) (S : W) : ℤ := (C.filter fun X => (S ∩ X).card = 9).card
def h (C : Fam) (S : W) : ℤ := if t C S = 0 then 1 else 0
def g (C : Fam) (S : W) : ℤ := if 1 ≤ t C S ∧ t C S ≤ 4 then 1 else 0
def e (C : Fam) (S : W) : ℤ := if 1 ≤ t C S ∧ t C S ≤ 3 then 1 else 0
def midB (C : Fam) (B : W) := (mids C).filter fun S => B ⊆ S
def midU (C : Fam) (U : W) := (mids C).filter fun S => S ⊆ U
def k (C : Fam) (B : W) : ℤ := ∑ S ∈ midB C B, h C S
def l (C : Fam) (B : W) : ℤ := ∑ S ∈ midB C B, g C S
def E (C : Fam) (B : W) : ℤ := ∑ S ∈ midB C B, e C S
def K (C : Fam) (U : W) : ℤ := ∑ S ∈ midU C U, h C S
def L (C : Fam) (U : W) : ℤ := ∑ S ∈ midU C U, g C S
def D (C : Fam) (U : W) : ℤ := (∑ S ∈ midU C U, (5 - t C S)) - 1
end Shell25
