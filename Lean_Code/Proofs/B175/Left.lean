import Lean_Code.Proofs.B175.Fiber
namespace CFMPA.B175
open CFMP7 CFMP7.Realization CFMP7.Spec
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
private theorem checkLeft_0_65 : RangeOK checkLeft 0 65 :=
  scan_sound (p:=checkLeft) (start:=0) (size:=65) (by decide +kernel)

private theorem checkLeft_65_131 : RangeOK checkLeft 65 131 :=
  scan_sound (p:=checkLeft) (start:=65) (size:=66) (by decide +kernel)

private theorem checkLeft_131_196 : RangeOK checkLeft 131 196 :=
  scan_sound (p:=checkLeft) (start:=131) (size:=65) (by decide +kernel)

private theorem checkLeft_196_262 : RangeOK checkLeft 196 262 :=
  scan_sound (p:=checkLeft) (start:=196) (size:=66) (by decide +kernel)

private theorem checkLeft_262_327 : RangeOK checkLeft 262 327 :=
  scan_sound (p:=checkLeft) (start:=262) (size:=65) (by decide +kernel)

private theorem checkLeft_327_393 : RangeOK checkLeft 327 393 :=
  scan_sound (p:=checkLeft) (start:=327) (size:=66) (by decide +kernel)

private theorem checkLeft_393_459 : RangeOK checkLeft 393 459 :=
  scan_sound (p:=checkLeft) (start:=393) (size:=66) (by decide +kernel)

private theorem checkLeft_459_525 : RangeOK checkLeft 459 525 :=
  scan_sound (p:=checkLeft) (start:=459) (size:=66) (by decide +kernel)

private theorem checkLeft_525_590 : RangeOK checkLeft 525 590 :=
  scan_sound (p:=checkLeft) (start:=525) (size:=65) (by decide +kernel)

private theorem checkLeft_590_656 : RangeOK checkLeft 590 656 :=
  scan_sound (p:=checkLeft) (start:=590) (size:=66) (by decide +kernel)

private theorem checkLeft_656_721 : RangeOK checkLeft 656 721 :=
  scan_sound (p:=checkLeft) (start:=656) (size:=65) (by decide +kernel)

private theorem checkLeft_721_787 : RangeOK checkLeft 721 787 :=
  scan_sound (p:=checkLeft) (start:=721) (size:=66) (by decide +kernel)

private theorem checkLeft_787_852 : RangeOK checkLeft 787 852 :=
  scan_sound (p:=checkLeft) (start:=787) (size:=65) (by decide +kernel)

private theorem checkLeft_852_918 : RangeOK checkLeft 852 918 :=
  scan_sound (p:=checkLeft) (start:=852) (size:=66) (by decide +kernel)

private theorem checkLeft_918_984 : RangeOK checkLeft 918 984 :=
  scan_sound (p:=checkLeft) (start:=918) (size:=66) (by decide +kernel)

private theorem checkLeft_984_1050 : RangeOK checkLeft 984 1050 :=
  scan_sound (p:=checkLeft) (start:=984) (size:=66) (by decide +kernel)

theorem checkLeft_ok : RangeOK checkLeft 0 1050 :=
  (glue (glue (glue (glue checkLeft_0_65 checkLeft_65_131) (glue checkLeft_131_196 checkLeft_196_262)) (glue (glue checkLeft_262_327 checkLeft_327_393) (glue checkLeft_393_459 checkLeft_459_525))) (glue (glue (glue checkLeft_525_590 checkLeft_590_656) (glue checkLeft_656_721 checkLeft_721_787)) (glue (glue checkLeft_787_852 checkLeft_852_918) (glue checkLeft_918_984 checkLeft_984_1050))))

end CFMPA.B175
#print axioms CFMPA.B175.checkLeft_ok
