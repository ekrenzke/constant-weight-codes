import NoFull29
import Low29
open Finset CWBounds
namespace K8
set_option maxHeartbeats 800000

theorem dis {C : Fam} {x : P} (o : One C x) : ∃ u ∈ C, ∃ v ∈ C, D u v = 2 := by
  by_contra! no
  have m (u : Word) (hu : u ∈ C) (v : Word) (hv : v ∈ C) : 1 ≤ dot u v := by
    by_cases e : u = v
    · subst v; simp [dot,o.h.1 u hu]
    have t := no u hu v hv
    simp only [D,cap,e,↓reduceIte,dot] at t
    unfold dot; omega
  have lim := (NF.cover o.h m).trans (sum_le_sum (fun y _ => NF.upperStar o.h y))
  rw [NF.rows o.h o.hc] at lim
  obtain ⟨hl,h,_⟩ := lows o
  have f (y : P) (_ : y ∈ univ) : deg C y * (loss C y - 1) - loss C y * (loss C y - 1) =
      (if loss C y = 2 then 4 else 0) - (if y = x then 8 else 0) := by
    have g : deg C y = 8 - loss C y := by unfold loss; omega
    rw [g]
    by_cases e : y = x
    · subst y; norm_num [o.hx]
    rcases h y e with a|a <;> norm_num [e,a]
  have eq := sum_congr rfl f
  rw [sum_sub_distrib,sum_sub_distrib] at eq
  unfold low at hl
  simp [← sum_filter, hl] at eq
  omega
end K8
