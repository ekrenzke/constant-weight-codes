import Batch85_0
import Batch85_1
import Batch85_2
import Batch85_3
import Batch85_4
import Batch85_5
import Batch85_6
import Batch85_7
import Batch85_8
import Batch85_9
import Batch85_10
import Batch85_11
import Batch85_12
import Batch85_13
import Batch85_14
import Batch85_15
import Batch85_16
import Batch85_17
import Batch85_18
import Batch85_19
import Batch85_20
import Batch85_21
import Batch85_22
import Batch85_23
import Batch85_24
import Batch85_25
import Batch85_26
import Batch85_27
namespace Rook
open Cover24
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false
private def okCuts85 (cs : Cuts85) := cs.all fun c => fastOK85 c.2.2.1 c.2.2.2

private lemma splitChecks (p q : Cuts85) (i : ℕ) (h : okCuts85 (p.take i))
    (he : q = p.drop i) (h' : okCuts85 q) : okCuts85 p := by
  unfold okCuts85 at *
  subst q
  rw [← List.take_append_drop i p, List.all_append, h, h']; rfl

private theorem testCuts85 : okCuts85 cuts85_4 = true := by
  refine splitChecks _ (cuts85_4.drop 13) 13 batch85_0 rfl ?_
  refine splitChecks _ (cuts85_4.drop 25) 12 batch85_1 rfl ?_
  refine splitChecks _ (cuts85_4.drop 33) 8 batch85_2 rfl ?_
  refine splitChecks _ (cuts85_4.drop 42) 9 batch85_3 rfl ?_
  refine splitChecks _ (cuts85_4.drop 48) 6 batch85_4 rfl ?_
  refine splitChecks _ (cuts85_4.drop 53) 5 batch85_5 rfl ?_
  refine splitChecks _ (cuts85_4.drop 62) 9 batch85_6 rfl ?_
  refine splitChecks _ (cuts85_4.drop 68) 6 batch85_7 rfl ?_
  refine splitChecks _ (cuts85_4.drop 74) 6 batch85_8 rfl ?_
  refine splitChecks _ (cuts85_4.drop 79) 5 batch85_9 rfl ?_
  refine splitChecks _ (cuts85_4.drop 83) 4 batch85_10 rfl ?_
  refine splitChecks _ (cuts85_4.drop 86) 3 batch85_11 rfl ?_
  refine splitChecks _ (cuts85_4.drop 88) 2 batch85_12 rfl ?_
  refine splitChecks _ (cuts85_4.drop 92) 4 batch85_13 rfl ?_
  refine splitChecks _ (cuts85_4.drop 96) 4 batch85_14 rfl ?_
  refine splitChecks _ (cuts85_4.drop 100) 4 batch85_15 rfl ?_
  refine splitChecks _ (cuts85_4.drop 112) 12 batch85_16 rfl ?_
  refine splitChecks _ (cuts85_4.drop 119) 7 batch85_17 rfl ?_
  refine splitChecks _ (cuts85_4.drop 129) 10 batch85_18 rfl ?_
  refine splitChecks _ (cuts85_4.drop 132) 3 batch85_19 rfl ?_
  refine splitChecks _ (cuts85_4.drop 139) 7 batch85_20 rfl ?_
  refine splitChecks _ (cuts85_4.drop 141) 2 batch85_21 rfl ?_
  refine splitChecks _ (cuts85_4.drop 145) 4 batch85_22 rfl ?_
  refine splitChecks _ (cuts85_4.drop 158) 13 batch85_23 rfl ?_
  refine splitChecks _ (cuts85_4.drop 164) 6 batch85_24 rfl ?_
  refine splitChecks _ (cuts85_4.drop 192) 28 batch85_25 rfl ?_
  refine splitChecks _ (cuts85_4.drop 209) 17 batch85_26 rfl ?_
  refine splitChecks _ (cuts85_4.drop 395) 186 batch85_27 rfl ?_
  rfl

theorem ok85_4 : GoodCuts85 cuts85_4 := by
  intro L C h c hc
  have e := testCuts85
  unfold okCuts85 at e
  exact fast85 h _ _ (List.all_eq_true.mp e c hc)
#print axioms ok85_4
end Rook
