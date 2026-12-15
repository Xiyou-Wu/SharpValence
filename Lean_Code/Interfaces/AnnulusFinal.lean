import Lean_Code.Interfaces.DisplaceActual
import Lean_Code.Proofs.RadialFinal

noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Assembly
open CFMPA.Descent CFMPA.Descent.Actual CFMPA.Cover CFMPA.Quant.Axis
open scoped unitInterval Classical
variable {T : Type} [Fintype T] [Nonempty T]

/-- The angular cap via R2's physical normalized disks and the grouped
subflows, valid at every local slot of the initial triangulation. -/
theorem turnbound (P : Pairing T) (h : Review.NoReturn P) (seven : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (u : SlotAt T) :
    dihedral P (cosh ∘ L) u < 21331/6800 ∧ (21331:ℝ)/6800 < π := by
  obtain ⟨Q,r,b,n,t,j,perm,labels,reads,ej,eq,mark,hw⟩ := marked_slot P h seven g u
  rw [← hw]
  exact MarkedTurn.bound r mark (fun A => Radial.grouped A)

end CFMPA.Quant.Physical.Tower
#print axioms CFMPA.Quant.Physical.Tower.turnbound
