import Lean_Code.Proofs.Octahedron
import Mathlib.MeasureTheory.Function.Jacobian

/-! Regular ideal octahedron in the Klein ball. -/
noncomputable section
namespace CFMPA.Oct
open CFMPA.Density CFMP7 CFMP7.Realization Set MeasureTheory

def oct : Set Param := {y | |y 0| + |y 1| + |y 2| ≤ 1}
def rho (y : Param) := 1/(1-(y 0^2+y 1^2+y 2^2))^2

end CFMPA.Oct
