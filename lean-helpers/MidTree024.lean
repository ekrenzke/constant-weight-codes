import LeftTree024
namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C0_2 : check 0 [2] := by decide +kernel
private theorem C0_3 : check 0 [3] := by decide +kernel
theorem ck0_4 : check 0 [0, 1, 2, 3] := (combine (combine ck0_2 C0_2) C0_3)
#print axioms ck0_4
end Rook.Search
