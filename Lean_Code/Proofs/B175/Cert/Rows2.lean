import Lean_Code.Proofs.B175.Cert.Table
namespace CFMPA.B175.Cert
open CFMPA.Family.Cert
open CFMPA.B175
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
private theorem rowOK70 : RangeOK rowOK 70 78 :=
  scan_sound (start := 70) (size := 8) (by decide +kernel)
private theorem rowOK78 : RangeOK rowOK 78 86 :=
  scan_sound (start := 78) (size := 8) (by decide +kernel)
private theorem rowOK86 : RangeOK rowOK 86 94 :=
  scan_sound (start := 86) (size := 8) (by decide +kernel)
private theorem rowOK94 : RangeOK rowOK 94 102 :=
  scan_sound (start := 94) (size := 8) (by decide +kernel)
private theorem rowOK102 : RangeOK rowOK 102 105 :=
  scan_sound (start := 102) (size := 3) (by decide +kernel)
theorem rows2 : RangeOK rowOK 70 105 :=
  (glue (glue rowOK70 rowOK78) (glue rowOK86 (glue rowOK94 rowOK102)))
end CFMPA.B175.Cert
