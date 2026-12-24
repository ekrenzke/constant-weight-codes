import Arc85
import ArcCheck24
namespace Rook
open Check24
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000

theorem arcScan85 {C : Code} (j : Fin 5) (p : Arc85 (model24 j) C) (A : Word) (h : A ∈ C) : mask A ∈ arcs24 j := by
  apply arcScan_sound (ms := ms24 j) (buckets := buckets24 j) _ _ (p.size A h) (p.arc A h)
  · fin_cases j
    · exact ms24_0_ok
    · exact ms24_1_ok
    · exact ms24_2_ok
    · exact ms24_3_ok
    · exact ms24_4_ok
  · fin_cases j
    · exact arcs24_0_ok
    · exact arcs24_1_ok
    · exact arcs24_2_ok
    · exact arcs24_3_ok
    · exact arcs24_4_ok
#print axioms arcScan85
end Rook
