import DualSearch33
namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_2_124 : top 2 2 (fun j : ℕ => decide (124 ≤ j ∧ j < 152)) = true := by decide +kernel
