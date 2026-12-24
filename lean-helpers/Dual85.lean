import Ok85
import ArcScan85
import Dual85_0
import Dual85_1
import Dual85_2
import Dual85_3
import Dual85_4


namespace Rook

/-- LP dual certificates exclude 63 arcs on all five representative line systems. -/
theorem forbid85 {C : Code} (j : Fin 5) (h : Arc85 (model24 j) C) : False := by
  have ha := arcScan85 j h
  fin_cases j
  · exact forbid85_0 h ha
  · exact forbid85_1 h ha
  · exact forbid85_2 h ha
  · exact forbid85_3 h ha
  · exact forbid85_4_aux ok85_4 h ha

end Rook
