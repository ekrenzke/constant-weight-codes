import CWBounds

namespace Pack50

def δ {P : Type} [DecidableEq P] (i j : P) : ℤ := if i = j then 1 else 0

structure Model {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    (σ : Equiv.Perm I) (U V : I → G → ℤ) (W : I → I → ℤ) : Prop where
  fi : Fintype.card I = 42
  gx : Fintype.card G = 7
  sn : ∀ i, σ i ≠ i
  ss : ∀ i, σ (σ i) = i
  mv : ∀ i a, V i a = U (σ i) a
  ur : ∀ i, ∑ a, U i a = 1
  uu : ∀ a b, ∑ i, U i a * U i b = 6 * δ a b
  uv : ∀ a b, ∑ i, U i a * V i b = 1 - δ a b
  ww : ∀ i j, ∑ t, W i t * W j t =
    1 + 7 * δ i j - δ (σ i) j - ∑ a, U i a * U j a - ∑ a, V i a * V j a
  ub : ∀ i a, U i a = 0 ∨ U i a = 1
  wb : ∀ i j, W i j = 0 ∨ W i j = 1

end Pack50
