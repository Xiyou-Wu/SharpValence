import Lean_Code.Proofs.B175.OnePoly

namespace CFMPA.B175
open CFMPA.Sharp
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
private theorem allOneBox_0 : RangeOK (boxValid) 0 25 :=
  scan_sound (p:=boxValid) (start:=0) (size:=25) (by decide +kernel)

private theorem allOneBox_1 : RangeOK (boxValid) 25 50 :=
  scan_sound (p:=boxValid) (start:=25) (size:=25) (by decide +kernel)

private theorem allOneBox_2 : RangeOK (boxValid) 50 75 :=
  scan_sound (p:=boxValid) (start:=50) (size:=25) (by decide +kernel)

private theorem allOneBox_3 : RangeOK (boxValid) 75 100 :=
  scan_sound (p:=boxValid) (start:=75) (size:=25) (by decide +kernel)

private theorem allOneBox_4 : RangeOK (boxValid) 100 125 :=
  scan_sound (p:=boxValid) (start:=100) (size:=25) (by decide +kernel)

private theorem allOneBox_5 : RangeOK (boxValid) 125 150 :=
  scan_sound (p:=boxValid) (start:=125) (size:=25) (by decide +kernel)

private theorem allOneBox_6 : RangeOK (boxValid) 150 175 :=
  scan_sound (p:=boxValid) (start:=150) (size:=25) (by decide +kernel)

private theorem allOneBox : RangeOK (boxValid) 0 175 :=
  (glue (glue allOneBox_0 (glue allOneBox_1 allOneBox_2)) (glue (glue allOneBox_3 allOneBox_4) (glue allOneBox_5 allOneBox_6)))


theorem box_delta (t : Fin 175) (ht : t ≠ 174)
    (x : Fin 6 → ℝ) (hx : ∀ i, 1 ≤ x i)
    (h : ∀ i, |x i - ((X (proj t i):ℝ)/10^40)| ≤ 1/10^6) :
    1 ≤ CFMP7.Gram.delta (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  box_sound t ht (allOneBox t.val (Nat.zero_le _) t.isLt) x hx h

end CFMPA.B175
