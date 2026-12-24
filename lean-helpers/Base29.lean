import CWBounds

namespace P29
open Finset
abbrev R := Fin 21
abbrev F := Fin 8
abbrev B := Fin 39
abbrev K := ZMod 3

structure Design where
  X : R → Finset B
  Y : F → Finset B
  reg : ∀ i, (X i).card = 7
  exc : ∀ i, (Y i).card = 6
  xx : ∀ i j, i ≠ j → (X i ∩ X j).card = 1
  xy : ∀ i j, (X i ∩ Y j).card = 1
  yy : ∀ i j, i ≠ j → (Y i ∩ Y j).card ≤ 1
  wt : ∀ b, (univ.filter fun i => b ∈ X i).card + (univ.filter fun i => b ∈ Y i).card = 5

namespace Design
variable (D : Design)
def x (b : B) := univ.filter fun i => b ∈ D.X i
def y (b : B) := univ.filter fun i => b ∈ D.Y i
def blocks (j : ℕ) := univ.filter fun b => (D.y b).card = j

def rel : Submodule K (R → K) where
  carrier := {v | ∀ b, ∑ i ∈ D.x b, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv b
    simp only [Pi.add_apply,sum_add_distrib,hu b,hv b,zero_add]
  smul_mem' := by
    intro a v hv b
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hv b,mul_zero]

end Design

def ct (v : R → K) (j : K) := (univ.filter fun i => v i = j).card

def cubicMat (N : F → Finset F) : Matrix F F K :=
  Matrix.of fun i j => if j ∈ N i then 0 else -1

end P29
