import Lean_Code.Proofs.B175.Fiber
namespace CFMPA.B175
open CFMP7 CFMP7.Realization CFMP7.Spec
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
private theorem checkTree_0_65 : RangeOK checkTree 0 65 :=
  scan_sound (p:=checkTree) (start:=0) (size:=65) (by decide +kernel)

private theorem checkTree_65_131 : RangeOK checkTree 65 131 :=
  scan_sound (p:=checkTree) (start:=65) (size:=66) (by decide +kernel)

private theorem checkTree_131_196 : RangeOK checkTree 131 196 :=
  scan_sound (p:=checkTree) (start:=131) (size:=65) (by decide +kernel)

private theorem checkTree_196_262 : RangeOK checkTree 196 262 :=
  scan_sound (p:=checkTree) (start:=196) (size:=66) (by decide +kernel)

private theorem checkTree_262_327 : RangeOK checkTree 262 327 :=
  scan_sound (p:=checkTree) (start:=262) (size:=65) (by decide +kernel)

private theorem checkTree_327_393 : RangeOK checkTree 327 393 :=
  scan_sound (p:=checkTree) (start:=327) (size:=66) (by decide +kernel)

private theorem checkTree_393_459 : RangeOK checkTree 393 459 :=
  scan_sound (p:=checkTree) (start:=393) (size:=66) (by decide +kernel)

private theorem checkTree_459_525 : RangeOK checkTree 459 525 :=
  scan_sound (p:=checkTree) (start:=459) (size:=66) (by decide +kernel)

private theorem checkTree_525_590 : RangeOK checkTree 525 590 :=
  scan_sound (p:=checkTree) (start:=525) (size:=65) (by decide +kernel)

private theorem checkTree_590_656 : RangeOK checkTree 590 656 :=
  scan_sound (p:=checkTree) (start:=590) (size:=66) (by decide +kernel)

private theorem checkTree_656_721 : RangeOK checkTree 656 721 :=
  scan_sound (p:=checkTree) (start:=656) (size:=65) (by decide +kernel)

private theorem checkTree_721_787 : RangeOK checkTree 721 787 :=
  scan_sound (p:=checkTree) (start:=721) (size:=66) (by decide +kernel)

private theorem checkTree_787_852 : RangeOK checkTree 787 852 :=
  scan_sound (p:=checkTree) (start:=787) (size:=65) (by decide +kernel)

private theorem checkTree_852_918 : RangeOK checkTree 852 918 :=
  scan_sound (p:=checkTree) (start:=852) (size:=66) (by decide +kernel)

private theorem checkTree_918_984 : RangeOK checkTree 918 984 :=
  scan_sound (p:=checkTree) (start:=918) (size:=66) (by decide +kernel)

private theorem checkTree_984_1050 : RangeOK checkTree 984 1050 :=
  scan_sound (p:=checkTree) (start:=984) (size:=66) (by decide +kernel)

theorem checkTree_ok : RangeOK checkTree 0 1050 :=
  (glue (glue (glue (glue checkTree_0_65 checkTree_65_131) (glue checkTree_131_196 checkTree_196_262)) (glue (glue checkTree_262_327 checkTree_327_393) (glue checkTree_393_459 checkTree_459_525))) (glue (glue (glue checkTree_525_590 checkTree_590_656) (glue checkTree_656_721 checkTree_721_787)) (glue (glue checkTree_787_852 checkTree_852_918) (glue checkTree_918_984 checkTree_984_1050))))

end CFMPA.B175
#print axioms CFMPA.B175.checkTree_ok
