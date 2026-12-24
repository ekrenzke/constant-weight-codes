import LeftTree124
namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C1_2 : check 1 [2] := by decide +kernel
private theorem C1_3 : check 1 [3] := by decide +kernel
theorem ck1_4 : check 1 [0, 1, 2, 3] := (combine (combine ck1_2 C1_2) C1_3)
#print axioms ck1_4
end Rook.Search
