import ArcMask23
namespace Rook
open Finset SmallLeave
structure Pack24 (L : Code) : Prop where
  card : #L = 22
  size : ∀ A ∈ L, #A = 5
  sep : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → #(A ∩ B) ≤ 1
  high : ∀ x, deg L {x} ≤ 5
structure Arc24 (L C : Code) : Prop where
  card : #C = 66
  size : ∀ A ∈ C, #A = 6
  arc : ∀ A ∈ C, ∀ B ∈ L, #(A ∩ B) ≤ 2
  one : ∀ x, deg L {x} + deg C {x} = 22
  two : ∀ x y, x ≠ y → deg L {x,y} + deg C {x,y} ≤ 5
  three : ∀ T : Word, T.card = 3 → deg C T ≤ 1
end Rook
