import FourEval
namespace P58.Four
set_option maxHeartbeats 0
theorem seg111 : segment 1 1 1 1 1 1 = true := by decide +kernel
theorem seg110 : segment 1 1 1 1 1 0 = true := by decide +kernel
theorem seg101 : segment 1 1 1 1 0 1 = true := by decide +kernel
theorem seg100 : segment 1 1 1 1 0 0 = true := by decide +kernel
theorem seg011 : segment 1 1 1 0 1 1 = true := by decide +kernel
theorem seg010 : segment 1 1 1 0 1 0 = true := by decide +kernel
theorem seg001 : segment 1 1 1 0 0 1 = true := by decide +kernel
theorem seg000 : segment 1 1 1 0 0 0 = true := by decide +kernel
theorem solves111 : solve 1 1 1 = true := by
  simp [solve, run, seg111, seg110, seg101, seg100, seg011, seg010, seg001, seg000]
theorem solves112 : solve 1 1 2 = true := by decide +kernel
theorem solves113 : solve 1 1 3 = true := by decide +kernel
theorem solves122 : solve 1 2 2 = true := by decide +kernel
theorem solves222 : solve 2 2 2 = true := by decide +kernel
