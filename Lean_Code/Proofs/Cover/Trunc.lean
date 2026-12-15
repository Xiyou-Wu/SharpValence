import Lean_Code.Proofs.Descent.Flux
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
namespace CFMPA.Density.Flux
open Set MeasureTheory Filter Topology
open scoped Classical

def trunc (l r z : ℝ) := max l (min r z)
end CFMPA.Density.Flux
