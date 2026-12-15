import Lean_Code.Proofs.B175.Cert.Table
namespace CFMPA.B175.Cert
open CFMPA.Family.Cert
open CFMPA.B175
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
private theorem rowOK105 : RangeOK rowOK 105 113 :=
  scan_sound (start := 105) (size := 8) (by decide +kernel)
private theorem rowOK113 : RangeOK rowOK 113 121 :=
  scan_sound (start := 113) (size := 8) (by decide +kernel)
private theorem rowOK121 : RangeOK rowOK 121 129 :=
  scan_sound (start := 121) (size := 8) (by decide +kernel)
private theorem rowOK129 : RangeOK rowOK 129 137 :=
  scan_sound (start := 129) (size := 8) (by decide +kernel)
private theorem rowOK137 : RangeOK rowOK 137 140 :=
  scan_sound (start := 137) (size := 3) (by decide +kernel)
theorem rows3 : RangeOK rowOK 105 140 :=
  (glue (glue rowOK105 rowOK113) (glue rowOK121 (glue rowOK129 rowOK137)))
end CFMPA.B175.Cert
