import Lean_Code.Proofs.B175.Cert.Rows0
import Lean_Code.Proofs.B175.Cert.Rows1
import Lean_Code.Proofs.B175.Cert.Rows2
import Lean_Code.Proofs.B175.Cert.Rows3
import Lean_Code.Proofs.B175.Cert.Rows4
import Lean_Code.Proofs.B175.Cert.Totals
namespace CFMPA.B175.Cert
open CFMPA.Family.Cert
open CFMPA.B175
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
theorem allrows : RangeOK rowOK 0 175 :=
  (glue (glue rows0 rows1) (glue rows2 (glue rows3 rows4)))
end CFMPA.B175.Cert
