import TTT23
open CWBounds Finset SmallLeave
namespace Rook
set_option maxHeartbeats 1000000

theorem evenSS (C : Code) (s : Y → ℕ) : Even (∑ x, ∑ y, s x*s y*D C x y) := by
  let f (x y : Y) := if x < y then s x*s y*D C x y else 0
  refine ⟨∑ x, ∑ y, f x y, ?_⟩
  conv_rhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro x _
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro y _
  rcases lt_trichotomy x y with h|h|h
  · simp [f,h,not_lt_of_ge h.le]
  · subst y; simp [f,D]
  · simp [f,h,not_lt_of_ge h.le,swapD (x:=x) (y:=y),mul_comm (s x)]
end Rook
#print axioms Rook.evenSS
