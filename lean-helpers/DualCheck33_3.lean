import DualSearch33
namespace P33.Z
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem z1_0_173 : top 1 0 (fun j : ℕ => decide (173 ≤ j)) = true := by decide +kernel
