import MidTree124
namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C1_4 : check 1 [4, 5] := by decide +kernel
private theorem C1_5 : check 1 [6] := by decide +kernel
private theorem C1_6 : check 1 [7, 8, 9] := by decide +kernel
private theorem C1_7 : check 1 [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] := by decide +kernel
theorem tree1 : check 1 (List.range (first 1)) := (combine (combine (combine (combine ck1_4 C1_4) C1_5) C1_6) C1_7)
#print axioms tree1
end Rook.Search
