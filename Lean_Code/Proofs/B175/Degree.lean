import Lean_Code.Proofs.B175.Fiber
namespace CFMPA.B175
open CFMP7 CFMP7.Realization CFMP7.Spec
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
private theorem checkDegree_0_73 : RangeOK checkDegree 0 73 :=
  scan_sound (p:=checkDegree) (start:=0) (size:=73) (by decide +kernel)

private theorem checkDegree_73_147 : RangeOK checkDegree 73 147 :=
  scan_sound (p:=checkDegree) (start:=73) (size:=74) (by decide +kernel)

theorem checkDegree_ok : RangeOK checkDegree 0 147 :=
  (glue checkDegree_0_73 checkDegree_73_147)

end CFMPA.B175
#print axioms CFMPA.B175.checkDegree_ok
