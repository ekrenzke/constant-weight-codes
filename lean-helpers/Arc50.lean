import Mathlib

namespace Pack50
open Finset

structure ArcSystem where
  R : Fin 7 → Fin 7 → Finset (Fin 7 × Fin 7)
  src : ∀ {i j}, i ≠ j → ∀ a, ((R i j).filter (fun p => p.1 = a)).card = if a = i then 0 else 1
  tgt : ∀ {i j}, i ≠ j → ∀ a, ((R i j).filter (fun p => p.2 = a)).card = if a = j then 0 else 1
  ne : ∀ {i j}, i ≠ j → ∀ {a b}, (a,b) ∈ R i j → a ≠ b
  rev : ∀ {i j}, i ≠ j → ∀ a b, (a,b) ∈ R i j ↔ (b,a) ∈ R j i
  dot : ∀ {i j k l}, i ≠ j → k ≠ l → (i,j) ≠ (k,l) →
      (R i j ∩ R k l).card = if i = k ∨ j = l ∨ (i = l ∧ j = k) then 0 else 1

end Pack50
