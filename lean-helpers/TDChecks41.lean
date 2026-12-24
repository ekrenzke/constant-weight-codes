import TD41
namespace P41.TD
open P33.C
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chk1 : checkTD 1108379664 = true := by decide +kernel
theorem chk2 : checkTD 1111622148 = true := by decide +kernel
theorem chk3 : checkTD 1108412424 = true := by decide +kernel
theorem chk4 : checkTD 1108378656 = true := by decide +kernel

theorem checked : ∀ x ∈ first, checkTD x = true := by
  have h : first = [1108379664,1111622148,1108412424,1108378656] := by decide +kernel
  intro x hx
  simp [h] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact chk1
  · exact chk2
  · exact chk3
  · exact chk4
end P41.TD
