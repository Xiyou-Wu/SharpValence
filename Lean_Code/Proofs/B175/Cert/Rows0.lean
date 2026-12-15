import Lean_Code.Proofs.B175.Cert.Table
namespace CFMPA.B175.Cert
open CFMPA.Family.Cert
open CFMPA.B175
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
private theorem rowOK0 : RangeOK rowOK 0 8 :=
  scan_sound (start := 0) (size := 8) (by decide +kernel)
private theorem rowOK8 : RangeOK rowOK 8 16 :=
  scan_sound (start := 8) (size := 8) (by decide +kernel)
private theorem rowOK16 : RangeOK rowOK 16 24 :=
  scan_sound (start := 16) (size := 8) (by decide +kernel)
private theorem rowOK24 : RangeOK rowOK 24 32 :=
  scan_sound (start := 24) (size := 8) (by decide +kernel)
private theorem rowOK32 : RangeOK rowOK 32 35 :=
  scan_sound (start := 32) (size := 3) (by decide +kernel)
theorem rows0 : RangeOK rowOK 0 35 :=
  (glue (glue rowOK0 rowOK8) (glue rowOK16 (glue rowOK24 rowOK32)))
end CFMPA.B175.Cert
