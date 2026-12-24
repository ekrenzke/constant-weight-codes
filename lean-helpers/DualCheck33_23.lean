import DualSearch33
namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_11_151 : top 2 11 (fun j : ℕ => decide (151 ≤ j)) = true := by decide +kernel
