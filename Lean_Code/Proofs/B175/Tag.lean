import Lean_Code.Proofs.B175.Fiber
namespace CFMPA.B175
open CFMP7 CFMP7.Realization CFMP7.Spec
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
private theorem checkTag_0_32 : RangeOK checkTag 0 32 :=
  scan_sound (p:=checkTag) (start:=0) (size:=32) (by decide +kernel)

private theorem checkTag_32_65 : RangeOK checkTag 32 65 :=
  scan_sound (p:=checkTag) (start:=32) (size:=33) (by decide +kernel)

private theorem checkTag_65_98 : RangeOK checkTag 65 98 :=
  scan_sound (p:=checkTag) (start:=65) (size:=33) (by decide +kernel)

private theorem checkTag_98_131 : RangeOK checkTag 98 131 :=
  scan_sound (p:=checkTag) (start:=98) (size:=33) (by decide +kernel)

private theorem checkTag_131_163 : RangeOK checkTag 131 163 :=
  scan_sound (p:=checkTag) (start:=131) (size:=32) (by decide +kernel)

private theorem checkTag_163_196 : RangeOK checkTag 163 196 :=
  scan_sound (p:=checkTag) (start:=163) (size:=33) (by decide +kernel)

private theorem checkTag_196_229 : RangeOK checkTag 196 229 :=
  scan_sound (p:=checkTag) (start:=196) (size:=33) (by decide +kernel)

private theorem checkTag_229_262 : RangeOK checkTag 229 262 :=
  scan_sound (p:=checkTag) (start:=229) (size:=33) (by decide +kernel)

private theorem checkTag_262_294 : RangeOK checkTag 262 294 :=
  scan_sound (p:=checkTag) (start:=262) (size:=32) (by decide +kernel)

private theorem checkTag_294_327 : RangeOK checkTag 294 327 :=
  scan_sound (p:=checkTag) (start:=294) (size:=33) (by decide +kernel)

private theorem checkTag_327_360 : RangeOK checkTag 327 360 :=
  scan_sound (p:=checkTag) (start:=327) (size:=33) (by decide +kernel)

private theorem checkTag_360_393 : RangeOK checkTag 360 393 :=
  scan_sound (p:=checkTag) (start:=360) (size:=33) (by decide +kernel)

private theorem checkTag_393_426 : RangeOK checkTag 393 426 :=
  scan_sound (p:=checkTag) (start:=393) (size:=33) (by decide +kernel)

private theorem checkTag_426_459 : RangeOK checkTag 426 459 :=
  scan_sound (p:=checkTag) (start:=426) (size:=33) (by decide +kernel)

private theorem checkTag_459_492 : RangeOK checkTag 459 492 :=
  scan_sound (p:=checkTag) (start:=459) (size:=33) (by decide +kernel)

private theorem checkTag_492_525 : RangeOK checkTag 492 525 :=
  scan_sound (p:=checkTag) (start:=492) (size:=33) (by decide +kernel)

private theorem checkTag_525_557 : RangeOK checkTag 525 557 :=
  scan_sound (p:=checkTag) (start:=525) (size:=32) (by decide +kernel)

private theorem checkTag_557_590 : RangeOK checkTag 557 590 :=
  scan_sound (p:=checkTag) (start:=557) (size:=33) (by decide +kernel)

private theorem checkTag_590_623 : RangeOK checkTag 590 623 :=
  scan_sound (p:=checkTag) (start:=590) (size:=33) (by decide +kernel)

private theorem checkTag_623_656 : RangeOK checkTag 623 656 :=
  scan_sound (p:=checkTag) (start:=623) (size:=33) (by decide +kernel)

private theorem checkTag_656_688 : RangeOK checkTag 656 688 :=
  scan_sound (p:=checkTag) (start:=656) (size:=32) (by decide +kernel)

private theorem checkTag_688_721 : RangeOK checkTag 688 721 :=
  scan_sound (p:=checkTag) (start:=688) (size:=33) (by decide +kernel)

private theorem checkTag_721_754 : RangeOK checkTag 721 754 :=
  scan_sound (p:=checkTag) (start:=721) (size:=33) (by decide +kernel)

private theorem checkTag_754_787 : RangeOK checkTag 754 787 :=
  scan_sound (p:=checkTag) (start:=754) (size:=33) (by decide +kernel)

private theorem checkTag_787_819 : RangeOK checkTag 787 819 :=
  scan_sound (p:=checkTag) (start:=787) (size:=32) (by decide +kernel)

private theorem checkTag_819_852 : RangeOK checkTag 819 852 :=
  scan_sound (p:=checkTag) (start:=819) (size:=33) (by decide +kernel)

private theorem checkTag_852_885 : RangeOK checkTag 852 885 :=
  scan_sound (p:=checkTag) (start:=852) (size:=33) (by decide +kernel)

private theorem checkTag_885_918 : RangeOK checkTag 885 918 :=
  scan_sound (p:=checkTag) (start:=885) (size:=33) (by decide +kernel)

private theorem checkTag_918_951 : RangeOK checkTag 918 951 :=
  scan_sound (p:=checkTag) (start:=918) (size:=33) (by decide +kernel)

private theorem checkTag_951_984 : RangeOK checkTag 951 984 :=
  scan_sound (p:=checkTag) (start:=951) (size:=33) (by decide +kernel)

private theorem checkTag_984_1017 : RangeOK checkTag 984 1017 :=
  scan_sound (p:=checkTag) (start:=984) (size:=33) (by decide +kernel)

private theorem checkTag_1017_1050 : RangeOK checkTag 1017 1050 :=
  scan_sound (p:=checkTag) (start:=1017) (size:=33) (by decide +kernel)

theorem checkTag_ok : RangeOK checkTag 0 1050 :=
  (glue (glue (glue (glue (glue checkTag_0_32 checkTag_32_65) (glue checkTag_65_98 checkTag_98_131)) (glue (glue checkTag_131_163 checkTag_163_196) (glue checkTag_196_229 checkTag_229_262))) (glue (glue (glue checkTag_262_294 checkTag_294_327) (glue checkTag_327_360 checkTag_360_393)) (glue (glue checkTag_393_426 checkTag_426_459) (glue checkTag_459_492 checkTag_492_525)))) (glue (glue (glue (glue checkTag_525_557 checkTag_557_590) (glue checkTag_590_623 checkTag_623_656)) (glue (glue checkTag_656_688 checkTag_688_721) (glue checkTag_721_754 checkTag_754_787))) (glue (glue (glue checkTag_787_819 checkTag_819_852) (glue checkTag_852_885 checkTag_885_918)) (glue (glue checkTag_918_951 checkTag_951_984) (glue checkTag_984_1017 checkTag_1017_1050)))))

end CFMPA.B175
#print axioms CFMPA.B175.checkTag_ok
