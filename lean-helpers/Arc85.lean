import Rook24
namespace Rook
open Finset SmallLeave
structure Arc85 (L C : Code) : Prop where
  card : #C = 63
  size : ∀ A ∈ C, #A = 6
  arc : ∀ A ∈ C, ∀ B ∈ L, #(A ∩ B) ≤ 2
  one : ∀ x, deg L {x} + deg C {x} ≤ 22
  two : ∀ x y, x ≠ y → deg L {x,y} + deg C {x,y} ≤ 5
  three : ∀ T : Word, T.card = 3 → deg C T ≤ 1
end Rook
