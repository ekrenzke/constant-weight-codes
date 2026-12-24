import Check33_1
import Check33_2
import Check33_3
import Check33_4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P33
open C
theorem noClique (f : Fin 15 → Equiv.Perm (Fin 6)) (hn : ∀ i x, f i x ≠ x)
    (ha : ∀ i j, i ≠ j → ∀ x y, f i x = f j x → f i y = f j y → x = y)
    (hg : ∀ i, (Finset.univ.filter (fun j => ∀ x, f i x ≠ f j x)).card ≤ 2) : False := by
  refine finish ?_ f hn ha hg
  have h : first = [1108379664,1111622148,1108412424,1108378656] := by decide +kernel
  intro x hx
  simp [h] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact chk1
  · exact chk2
  · exact chk3
  · exact chk4
end P33
#print axioms P33.noClique
