import Plane43
open Finset ExtendPlane
namespace Cap31
abbrev P43 := Fin 43
abbrev F6 := Fin 6
structure Grid (C : Finset (Finset P43)) (A : Finset P43) where
  r : F6 → Finset P43
  c : F6 → Finset P43
  s : F6 → Finset P43
  rr : ∀ i, r i ∈ C ∧ ∃ a ∈ r i ∩ A, deg C a = 7
  cc : ∀ i, c i ∈ C ∧ ∃ a ∈ c i ∩ A, deg C a = 7
  ss : ∀ i, s i ∈ C ∧ ∃ a ∈ s i ∩ A, deg C a = 7
  x : F6 → F6 → P43
  off : ∀ i j, x i j ∉ A
  inj : ∀ i j k l, x i j = x k l → i = k ∧ j = l
  onto : ∀ a ∉ A, ∃ i j, x i j = a
  f : F6 → F6 → F6
  row : ∀ i, Function.Injective (f i)
  col : ∀ j, Function.Injective (fun i => f i j)
  hit : ∀ i j, x i j ∈ r i ∧ x i j ∈ c j ∧ x i j ∈ s (f i j)
end Cap31
