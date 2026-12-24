import Frame4
namespace Rook
open Finset

structure Proto4 (P : Base4) where
  a : Fin 3 → Y
  u : Fin 3 → Fin 3 → Y
  d : Word
  part : Fin 3 → Fin 3 → Word
  am : ∀ i, a i ∈ P.A
  um : ∀ i j, u i j ∈ P.H
  dm : ∀ z ∈ d, z ∈ P.H
  ai : Function.Injective a
  ui : ∀ {i j k l}, u i j = u k l → i = k ∧ j = l
  dc : d.card = 9
  ud : ∀ i j, u i j ∉ d
  rowB : ∀ i, ({P.b, a (i+1), u i 0, u i 1, u i 2} : Word) ∈ P.line
  rowA : ∀ i t, insert (a i) (insert (u i t) (part i t)) ∈ P.line
  pc : ∀ i t, (part i t).card = 3
  ps : ∀ i t, part i t ⊆ d

end Rook
