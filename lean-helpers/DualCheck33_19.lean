import DualSearch33
namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_3_111 : top 2 3 (fun j : ℕ => decide (111 ≤ j ∧ j < 118)) = true := by decide +kernel
