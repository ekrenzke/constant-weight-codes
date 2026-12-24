import DualSearch33
namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_3_0 : top 1 3 (fun j : ℕ => decide (0 ≤ j ∧ j < 135)) = true := by decide +kernel
