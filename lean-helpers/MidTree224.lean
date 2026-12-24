import LeftTree224
namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C2_2 : check 2 [2] := by decide +kernel
private theorem C2_3 : check 2 [3] := by decide +kernel
theorem ck2_4 : check 2 [0, 1, 2, 3] := (combine (combine ck2_2 C2_2) C2_3)
#print axioms ck2_4
end Rook.Search
