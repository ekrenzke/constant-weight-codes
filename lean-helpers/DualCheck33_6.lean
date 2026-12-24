import DualSearch33
namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_2_146 : top 1 2 (fun j : ℕ => decide (146 ≤ j)) = true := by decide +kernel
