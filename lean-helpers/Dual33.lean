import Mathlib
open Finset
namespace P33
abbrev F := Fin 6
abbrev Cell := F × F
structure Dual where
  miss : Finset Cell
  j : F
  S : Finset (Finset Cell)
  B : Finset (Finset Cell)
  count : miss.card = 6 ∨ miss.card = 7
  rows : ∀ x, ∃ y, (x,y) ∈ miss
  cols : ∀ y, ∃ x, (x,y) ∈ miss
  twice : miss.card = 7 → ∃ x z, x ≠ z ∧ (x,j) ∈ miss ∧ (z,j) ∈ miss
  size : 10 ≤ S.card
  six : miss.card = 6 → 14 ≤ S.card
  many : 14 ≤ S.card ∨ 15 ≤ S.card + B.card
  full : ∀ s ∈ S, s.card = 6
  part : ∀ b ∈ B, b.card = 5 ∧ ∀ x, (x,j) ∉ b
  ok : ∀ s ∈ S ∪ B, Disjoint s miss ∧ Set.InjOn Prod.fst (s : Set Cell) ∧ Set.InjOn Prod.snd (s : Set Cell)
  lin : ∀ s ∈ S ∪ B, ∀ t ∈ S ∪ B, s ≠ t → (s ∩ t).card ≤ 1
  dis : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → Disjoint b c

def forbidden (k : ℕ) (x y : F) : Prop :=
  if k = 0 then x = y else if k = 1 then x = y ∨ (x = 0 ∧ y = 1) else
  (x < 2 ∧ y = 2) ∨ (x = 2 ∧ y < 2) ∨ (3 ≤ x ∧ x = y)

def Normal (k : ℕ) (D : Dual) := (∀ x y, (x,y) ∈ D.miss ↔ forbidden k x y) ∧ (k = 0 ∧ 14 ≤ D.S.card ∨ k = 1 ∧ D.j = 1 ∨ k = 2 ∧ D.j = 2)
end P33
