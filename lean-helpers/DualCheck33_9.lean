import DualSearch33
namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_3_150 : top 1 3 (fun j : ℕ => decide (150 ≤ j)) = true := by decide +kernel
theorem z1_11_0 : top 1 11 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
theorem z1_12_0 : top 1 12 (fun j : ℕ => decide (0 ≤ j)) = true := by decide +kernel
