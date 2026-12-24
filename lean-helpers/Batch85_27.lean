import Table85
import Fast85
namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

theorem batch85_27 : (((cuts85_4.drop 209).take 186).all fun c => fastOK85 c.2.2.1 c.2.2.2) = true := by decide +kernel
#print axioms batch85_27
end Rook
