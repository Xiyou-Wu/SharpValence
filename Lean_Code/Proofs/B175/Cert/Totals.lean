import Lean_Code.Proofs.B175.Cert.Table
namespace CFMPA.B175.Cert
open CFMPA.Family.Cert
open CFMPA.B175
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
private theorem sumOK0 : RangeOK sumOK 0 64 :=
  scan_sound (start := 0) (size := 64) (by decide +kernel)
private theorem sumOK64 : RangeOK sumOK 64 128 :=
  scan_sound (start := 64) (size := 64) (by decide +kernel)
private theorem sumOK128 : RangeOK sumOK 128 147 :=
  scan_sound (start := 128) (size := 19) (by decide +kernel)
theorem totals : RangeOK sumOK 0 147 :=
  (glue sumOK0 (glue sumOK64 sumOK128))
end CFMPA.B175.Cert
