import Mathlib
open Finset
namespace P33

/-- Cell 5x+y, except cell (0,0) is absent and we use 0 and 25 for flags. -/
def gx (a : Fin 26) : ℕ := a.val / 5
def gy (a : Fin 26) : ℕ := if a = 0 then 5 else a.val % 5

structure Grid where
  S : Finset (Fin 33)
  g : Fin 33 → Fin 4
  p : Fin 33 → Finset (Fin 26)
  size : 14 ≤ S.card
  sizeG : ∀ k, (S.filter fun i => g i = k).card ≤ 5
  card : ∀ i ∈ S, (p i).card = 5
  hor : ∀ i ∈ S, ∀ a b, a ∈ p i → b ∈ p i → gx a = gx b → gx a ≠ 5 → a = b
  ver : ∀ i ∈ S, ∀ a b, a ∈ p i → b ∈ p i → gy a = gy b → gy a ≠ 5 → a = b
  same : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → g i = g j → Disjoint (p i) (p j)
  lin : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (p i ∩ p j).card ≤ 1
  gap : ∀ i ∈ S, (S.filter (fun j => g j ≠ g i ∧ Disjoint (p i) (p j))).card +
    (p i ∩ {0,25}).card ≤ 2

end P33
