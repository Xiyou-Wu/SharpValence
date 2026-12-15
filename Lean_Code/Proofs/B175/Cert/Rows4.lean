import Lean_Code.Proofs.B175.Cert.Table
namespace CFMPA.B175.Cert
open CFMPA.Family.Cert
open CFMPA.B175
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
private theorem rowOK140 : RangeOK rowOK 140 148 :=
  scan_sound (start := 140) (size := 8) (by decide +kernel)
private theorem rowOK148 : RangeOK rowOK 148 156 :=
  scan_sound (start := 148) (size := 8) (by decide +kernel)
private theorem rowOK156 : RangeOK rowOK 156 164 :=
  scan_sound (start := 156) (size := 8) (by decide +kernel)
private theorem rowOK164 : RangeOK rowOK 164 172 :=
  scan_sound (start := 164) (size := 8) (by decide +kernel)
private theorem rowOK172 : RangeOK rowOK 172 175 :=
  scan_sound (start := 172) (size := 3) (by decide +kernel)
theorem rows4 : RangeOK rowOK 140 175 :=
  (glue (glue rowOK140 rowOK148) (glue rowOK156 (glue rowOK164 rowOK172)))
end CFMPA.B175.Cert
