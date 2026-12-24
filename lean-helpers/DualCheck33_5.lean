import DualSearch33
namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_2_133 : top 1 2 (fun j : ℕ => decide (133 ≤ j ∧ j < 146)) = true := by decide +kernel
