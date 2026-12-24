import Root24
namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C1_0 : check 1 [0] := by decide +kernel
private theorem C1_1 : check 1 [1] := by decide +kernel
theorem ck1_2 : check 1 [0, 1] := (combine C1_0 C1_1)
#print axioms ck1_2
end Rook.Search
