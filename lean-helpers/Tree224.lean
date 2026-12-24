import MidTree224
namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C2_4 : check 2 [4, 5] := by decide +kernel
private theorem C2_5 : check 2 [6, 7] := by decide +kernel
private theorem C2_6 : check 2 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] := by decide +kernel
theorem tree2 : check 2 (List.range (first 2)) := (combine (combine (combine ck2_4 C2_4) C2_5) C2_6)
#print axioms tree2
end Rook.Search
