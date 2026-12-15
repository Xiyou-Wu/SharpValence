import Lean_Code.Proofs.Sharp.Boundary
import Lean_Code.Proofs.Sharp.Strict
import Lean_Code.Proofs.Sharp.Charts
import Lean_Code.MainTheorem
import Lean_Code.Foundations.Geometry.OrientationLine

/-! R2, Corollary 1.2. The hypotheses on the underlying manifold. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel TopologicalSpace
open scoped Classical

/-- The oriented triangulation convention is to choose a sign on every
tetrahedron for which every prescribed face map reverses induced orientations.
The underlying topological manifold is the fixed affine truncation quotient. -/
def OrientedManifold {T : Type} (Q : Pairing T) : Prop :=
  FaceSigns Q ∧ CompactSpace (FixedCore Q) ∧ T2Space (FixedCore Q) ∧
  SecondCountableTopology (FixedCore Q) ∧ ConnectedSpace (FixedCore Q) ∧
  (∀ x, LocalHalfSpace (boundary (standard_compatible Q)) x) ∧
  IsConnected (boundary (standard_compatible Q))

def ManifoldGuarantees (n : ℕ) : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (Q : Pairing T),
    OrientedManifold Q → (∃ a, Strict Q a) → (∀ e, n ≤ degree Q e) → Realized Q

end CFMPA.Sharp
