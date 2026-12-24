import MidTree024
namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C0_4 : check 0 [4, 5] := by decide +kernel
private theorem C0_5 : check 0 [6, 7, 8] := by decide +kernel
private theorem C0_6 : check 0 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] := by decide +kernel
theorem tree0 : check 0 (List.range (first 0)) := (combine (combine (combine ck0_4 C0_4) C0_5) C0_6)
#print axioms tree0
end Rook.Search
