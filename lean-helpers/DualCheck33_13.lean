import DualSearch33
namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z2_0_138 : top 2 0 (fun j : ℕ => decide (138 ≤ j)) = true := by decide +kernel
