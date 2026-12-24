import DualSearch33
namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_12_0 : top 2 12 (fun j : ℕ => decide (0 ≤ j ∧ j < 171)) = true := by decide +kernel
