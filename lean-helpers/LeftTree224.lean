import Root24
namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C2_0 : check 2 [0] := by decide +kernel
private theorem C2_1 : check 2 [1] := by decide +kernel
theorem ck2_2 : check 2 [0, 1] := (combine C2_0 C2_1)
#print axioms ck2_2
end Rook.Search
