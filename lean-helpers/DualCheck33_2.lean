import DualSearch33
namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_0_133 : top 1 0 (fun j : ℕ => decide (133 ≤ j ∧ j < 173)) = true := by decide +kernel
