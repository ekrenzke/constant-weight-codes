import CWBounds
namespace Cap31
def Good (L : Fin 6 → Fin 6 → Fin 6) (i j : Fin 6) : Prop :=
  ∃ t : Fin 4 → Fin 6 → Fin 6, (∀ a, Function.Injective (t a)) ∧
    (∀ a, Function.Injective fun r => L r (t a r)) ∧ (∀ a, t a i = j) ∧
    ∀ r, r ≠ i → Function.Injective fun a => t a r

def Shared (L : Fin 6 → Fin 6 → Fin 6) : Prop :=
  (∃ i, ∀ x y, Good L x y → x = i) ∨ (∃ j, ∀ x y, Good L x y → y = j) ∨
  (∃ k, ∀ x y, Good L x y → L x y = k)
end Cap31
