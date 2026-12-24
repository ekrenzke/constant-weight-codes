import Root24
namespace Rook.Search
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem C0_0 : check 0 [0] := by decide +kernel
private theorem C0_1 : check 0 [1] := by decide +kernel
theorem ck0_2 : check 0 [0, 1] := (combine C0_0 C0_1)
#print axioms ck0_2
end Rook.Search
