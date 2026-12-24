import Checks24
import Conclude24
open K8
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem solution : CWBounds.UpperBound 29 12 8 23 := by
  apply K8.bound23
  refine clearCons (clearAux _ _ _ allow0 done0) ?_
  refine clearCons (clearAux _ _ _ allow1 done1) ?_
  refine clearCons (clearAux _ _ _ allow2 done2) ?_
  refine clearCons (clearAux _ _ _ allow3 done3) ?_
  refine clearCons (clearAux _ _ _ allow4 done4) ?_
  refine clearCons (clearAux _ _ _ allow5 done5) ?_
  refine clearCons (clearAux _ _ _ allow6 done6) ?_
  refine clearCons (clearAux _ _ _ allow7 done7) ?_
  refine clearCons (clearAux _ _ _ allow8 done8) ?_
  refine clearCons (clearAux _ _ _ allow9 done9) ?_
  refine clearCons (clearAux _ _ _ allow10 done10) ?_
  refine clearCons (clearAux _ _ _ allow11 done11) ?_
  refine clearCons (clearAux _ _ _ allow12 done12) ?_
  refine clearCons (clearAux _ _ _ allow13 done13) ?_
  refine clearCons (clearAux _ _ _ allow14 done14) ?_
  refine clearCons (clearAux _ _ _ allow15 done15) ?_
  refine clearCons (clearAux _ _ _ allow16 done16) ?_
  refine clearCons (clearAux _ _ _ allow17 done17) ?_
  refine clearCons (clearAux _ _ _ allow18 done18) ?_
  refine clearCons (clearAux _ _ _ allow19 done19) ?_
  refine clearCons (clearAux _ _ _ allow20 done20) ?_
  refine clearCons (clearAux _ _ _ allow21 done21) ?_
  refine clearCons (clearAux _ _ _ allow22 done22) ?_
  refine clearCons (clearAux _ _ _ allow23 done23) ?_
  refine clearCons (clearAux _ _ _ allow24 done24) ?_
  refine clearCons (clearAux _ _ _ allow25 done25) ?_
  refine clearCons (clearAux _ _ _ allow26 done26) ?_
  refine clearCons (clearAux _ _ _ allow27 done27) ?_
  refine clearCons (clearAux _ _ _ allow28 done28) ?_
  refine clearCons (clearAux _ _ _ allow29 done29) ?_
  refine clearCons (clearAux _ _ _ allow30 done30) ?_
  refine clearCons (clearAux _ _ _ allow31 done31) ?_
  refine clearCons (clearAux _ _ _ allow32 done32) ?_
  refine clearCons (clearAux _ _ _ allow33 done33) ?_
  refine clearCons (clearAux _ _ _ allow34 done34) ?_
  refine clearCons (clearAux _ _ _ allow35 done35) ?_
  refine clearCons (clearAux _ _ _ allow36 done36) ?_
  refine clearCons (clearAux _ _ _ allow37 done37) ?_
  refine clearCons (clearAux _ _ _ allow38 done38) ?_
  refine clearCons (clearAux _ _ _ allow39 done39) ?_
  refine clearCons (clearAux _ _ _ allow40 done40) ?_
  refine clearCons (clearAux _ _ _ allow41 done41) ?_
  refine clearCons (clearAux _ _ _ allow42 done42) ?_
  refine clearCons (clearAux _ _ _ allow43 done43) ?_
  refine clearCons (clearAux _ _ _ allow44 done44) ?_
  refine clearCons (clearAux _ _ _ allow45 done45) ?_
  refine clearCons (clearAux _ _ _ allow46 done46) ?_
  refine clearCons (clearAux _ _ _ allow47 done47) ?_
  refine clearCons (clearAux _ _ _ allow48 done48) ?_
  refine clearCons (clearAux _ _ _ allow49 done49) ?_
  refine clearCons (clearAux _ _ _ allow50 done50) ?_
  refine clearCons (clearAux _ _ _ allow51 done51) ?_
  refine clearCons (clearAux _ _ _ allow52 done52) ?_
  refine clearCons (clearAux _ _ _ allow53 done53) ?_
  refine clearCons (clearAux _ _ _ allow54 done54) ?_
  refine clearCons (clearAux _ _ _ allow55 done55) ?_
  refine clearCons (clearAux _ _ _ allow56 done56) ?_
  refine clearCons (clearAux _ _ _ allow57 done57) ?_
  refine clearCons (clearAux _ _ _ allow58 done58) ?_
  refine clearCons (clearAux _ _ _ allow59 done59) ?_
  refine clearCons (clearAux _ _ _ allow60 done60) ?_
  refine clearCons (clearAux _ _ _ allow61 done61) ?_
  refine clearCons (clearAux _ _ _ allow62 done62) ?_
  refine clearCons (clearAux _ _ _ allow63 done63) ?_
  refine clearCons (clearAux _ _ _ allow64 done64) ?_
  refine clearCons (clearAux _ _ _ allow65 done65) ?_
  refine clearCons (clearAux _ _ _ allow66 done66) ?_
  refine clearCons (clearAux _ _ _ allow67 done67) ?_
  refine clearCons (clearAux _ _ _ allow68 done68) ?_
  exact fun p h => False.elim (List.not_mem_nil h)
#print axioms solution
