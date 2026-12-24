import Base4
namespace Rook
open Finset

structure Frame4 (P : Base4) where
  a : Fin 3 → Y
  u : Fin 3 → Fin 3 → Y
  d : Fin 3 → Fin 3 → Y
  am : ∀ i, a i ∈ P.A
  um : ∀ i j, u i j ∈ P.H
  dm : ∀ i j, d i j ∈ P.H
  ai : Function.Injective a
  ui : ∀ {i j k l}, u i j = u k l → i = k ∧ j = l
  di : ∀ {i j k l}, d i j = d k l → i = k ∧ j = l
  ud : ∀ i j k l, u i j ≠ d k l
  rowB : ∀ i, ({P.b, a (i+1), u i 0, u i 1, u i 2} : Word) ∈ P.line
  rowA : ∀ i t, ({a i, u i t, d 0 t, d 1 (t-i), d 2 (t-2*i)} : Word) ∈ P.line

namespace Frame4
variable {P : Base4}
def Last (F : Frame4 P) : Prop := ∀ i j,
   ({F.d i (j+1), F.d i (j+2), F.u 0 j, F.u 1 (j+i), F.u 2 (j+2*i)} : Word) ∈ P.line
end Frame4
end Rook
