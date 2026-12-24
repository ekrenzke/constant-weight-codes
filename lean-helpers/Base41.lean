import Mathlib

namespace P41
open Finset

/-- Four groups of six 6-subsets, orthogonal between groups. -/
structure TD where
  S : Fin 4 → Fin 6 → Finset (Fin 41)
  size : ∀ a i, (S a i).card = 6
  same : ∀ a i j, i ≠ j → (S a i ∩ S a j).card = 0
  diff : ∀ a b i j, a ≠ b → (S a i ∩ S b j).card = 1

end P41
