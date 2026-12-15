import Lean_Code.Proofs.B175.Data
import Lean_Code.Proofs.B175.OneCheck
import Lean_Code.Proofs.B175.OneTable

namespace CFMPA.B175
open CFMPA.Sharp
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
private theorem allOne_0 : RangeOK (via P cornerRoute) 0 35 :=
  scan_sound (p:=via P cornerRoute) (start:=0) (size:=35) (by decide +kernel)

private theorem allOne_1 : RangeOK (via P cornerRoute) 35 70 :=
  scan_sound (p:=via P cornerRoute) (start:=35) (size:=35) (by decide +kernel)

private theorem allOne_2 : RangeOK (via P cornerRoute) 70 105 :=
  scan_sound (p:=via P cornerRoute) (start:=70) (size:=35) (by decide +kernel)

private theorem allOne_3 : RangeOK (via P cornerRoute) 105 140 :=
  scan_sound (p:=via P cornerRoute) (start:=105) (size:=35) (by decide +kernel)

private theorem allOne_4 : RangeOK (via P cornerRoute) 140 175 :=
  scan_sound (p:=via P cornerRoute) (start:=140) (size:=35) (by decide +kernel)

private theorem allOne_5 : RangeOK (via P cornerRoute) 175 210 :=
  scan_sound (p:=via P cornerRoute) (start:=175) (size:=35) (by decide +kernel)

private theorem allOne_6 : RangeOK (via P cornerRoute) 210 245 :=
  scan_sound (p:=via P cornerRoute) (start:=210) (size:=35) (by decide +kernel)

private theorem allOne_7 : RangeOK (via P cornerRoute) 245 280 :=
  scan_sound (p:=via P cornerRoute) (start:=245) (size:=35) (by decide +kernel)

private theorem allOne_8 : RangeOK (via P cornerRoute) 280 315 :=
  scan_sound (p:=via P cornerRoute) (start:=280) (size:=35) (by decide +kernel)

private theorem allOne_9 : RangeOK (via P cornerRoute) 315 350 :=
  scan_sound (p:=via P cornerRoute) (start:=315) (size:=35) (by decide +kernel)

private theorem allOne_10 : RangeOK (via P cornerRoute) 350 385 :=
  scan_sound (p:=via P cornerRoute) (start:=350) (size:=35) (by decide +kernel)

private theorem allOne_11 : RangeOK (via P cornerRoute) 385 420 :=
  scan_sound (p:=via P cornerRoute) (start:=385) (size:=35) (by decide +kernel)

private theorem allOne_12 : RangeOK (via P cornerRoute) 420 455 :=
  scan_sound (p:=via P cornerRoute) (start:=420) (size:=35) (by decide +kernel)

private theorem allOne_13 : RangeOK (via P cornerRoute) 455 490 :=
  scan_sound (p:=via P cornerRoute) (start:=455) (size:=35) (by decide +kernel)

private theorem allOne_14 : RangeOK (via P cornerRoute) 490 525 :=
  scan_sound (p:=via P cornerRoute) (start:=490) (size:=35) (by decide +kernel)

private theorem allOne_15 : RangeOK (via P cornerRoute) 525 560 :=
  scan_sound (p:=via P cornerRoute) (start:=525) (size:=35) (by decide +kernel)

private theorem allOne_16 : RangeOK (via P cornerRoute) 560 595 :=
  scan_sound (p:=via P cornerRoute) (start:=560) (size:=35) (by decide +kernel)

private theorem allOne_17 : RangeOK (via P cornerRoute) 595 630 :=
  scan_sound (p:=via P cornerRoute) (start:=595) (size:=35) (by decide +kernel)

private theorem allOne_18 : RangeOK (via P cornerRoute) 630 665 :=
  scan_sound (p:=via P cornerRoute) (start:=630) (size:=35) (by decide +kernel)

private theorem allOne_19 : RangeOK (via P cornerRoute) 665 700 :=
  scan_sound (p:=via P cornerRoute) (start:=665) (size:=35) (by decide +kernel)

private theorem allOne : RangeOK (via P cornerRoute) 0 700 :=
  (glue (glue (glue (glue allOne_0 allOne_1) (glue allOne_2 (glue allOne_3 allOne_4))) (glue (glue allOne_5 allOne_6) (glue allOne_7 (glue allOne_8 allOne_9)))) (glue (glue (glue allOne_10 allOne_11) (glue allOne_12 (glue allOne_13 allOne_14))) (glue (glue allOne_15 allOne_16) (glue allOne_17 (glue allOne_18 allOne_19)))))


theorem oneVertex : OneVertex P :=
  one_of_routes P cornerRoute (fun n hn => allOne n (Nat.zero_le n) hn)

end CFMPA.B175
