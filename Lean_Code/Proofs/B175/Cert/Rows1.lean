import Lean_Code.Proofs.B175.Cert.Table
namespace CFMPA.B175.Cert
open CFMPA.Family.Cert
open CFMPA.B175
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
private theorem rowOK35 : RangeOK rowOK 35 43 :=
  scan_sound (start := 35) (size := 8) (by decide +kernel)
private theorem rowOK43 : RangeOK rowOK 43 51 :=
  scan_sound (start := 43) (size := 8) (by decide +kernel)
private theorem rowOK51 : RangeOK rowOK 51 59 :=
  scan_sound (start := 51) (size := 8) (by decide +kernel)
private theorem rowOK59 : RangeOK rowOK 59 67 :=
  scan_sound (start := 59) (size := 8) (by decide +kernel)
private theorem rowOK67 : RangeOK rowOK 67 70 :=
  scan_sound (start := 67) (size := 3) (by decide +kernel)
theorem rows1 : RangeOK rowOK 35 70 :=
  (glue (glue rowOK35 rowOK43) (glue rowOK51 (glue rowOK59 rowOK67)))
end CFMPA.B175.Cert
