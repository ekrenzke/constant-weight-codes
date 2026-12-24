import CWBounds
open Finset Module
namespace Cap44
abbrev Pt := Fin 44
structure State where
  L : Finset Pt
  size : #L = 21
  G : Pt → Finset Pt
  loop : ∀ i, i ∉ G i
  sym : ∀ i j, i ∈ G j → j ∈ G i
  low : ∀ i ∈ L, #(G i) = 7
  high : ∀ i ∉ L, #(G i) = 1
  K : Submodule ℝ (Pt → ℝ)
  dimK : 3 ≤ finrank ℝ K
  tle : ∀ i ∈ L, #(G i \ L) ≤ 1
  zeroL : ∀ x ∈ K, ∑ i ∈ L, x i = 7 * ∑ j, x j
  loK : ∀ x ∈ K, ∀ i ∈ L, 5 * x i = (∑ j ∈ G i, x j) - ∑ j, x j
  hiK : ∀ x ∈ K, ∀ i ∉ L, 6 * x i = (∑ j ∈ G i, x j) - ∑ j, x j
namespace State
variable (P : State)
def t (i : Pt) : ℕ := #(P.G i \ P.L)
noncomputable def T : ℝ := ∑ i ∈ P.L, (P.t i : ℝ)
noncomputable def beta : ℝ := if P.T ≤ 8 then 13/100 else 9/100
noncomputable def B (i j : Pt) : ℝ := (if j ∈ P.G i then 1 else 0) +
  (if j = i then 1 + (P.t i : ℝ)/6 else 0) - (1+(P.t i : ℝ)/6)/7 - P.beta * ((P.t j : ℝ) + (42 + P.T)/35)
end State
end Cap44
namespace Cap44
abbrev Fam := Finset (Finset Pt)
def deg (C : Fam) (i : Pt) : ℕ := #(C.filter (i ∈ ·))
def lows (C : Fam) := univ.filter (fun i : Pt => deg C i = 6)
def gaps (C : Fam) (i : Pt) := univ.filter (fun j : Pt => j ≠ i ∧ ∀ A ∈ C, i ∈ A → j ∉ A)
def Van (C : Fam) (x : Pt → ℝ) : Prop := ∀ A ∈ C, ∑ i ∈ A, x i = 0
end Cap44
