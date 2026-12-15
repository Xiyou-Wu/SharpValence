import Lean_Code.Proofs.Cover.SeedLength
import Lean_Code.Proofs.Family.Belt

/-! R2 §8, lines 1862–1885. Lower length estimate by the d angular flows
on a common geometric development. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMP7 CFMP7.Ball CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis Real
open CFMPA.Descent CFMPA.Descent.Actual CFMPA.Cover CFMPA.Cover.Layers
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] [Nonempty T]


theorem angular_lower (P : Pairing T) (h : Review.NoReturn P) (seven : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (e : Spec.Edge P) :
    2.98 < degree P e * L e ∧ π^2/(2*(1+Astar)) ≤ degree P e * L e := by
  refine on_seed P h seven g (fun z => 2.98 < z ∧ π^2/(2*(1+Astar)) ≤ z) ?_ e
  intro U inst live P Q w seven rel n t labels hn D g reads x y star d r hd p
  obtain ⟨C,hC,H⟩ := finite_lengths (t := t) P base reads
  exact w.branch_length seven rel labels hn hC H star r p
    (w.belt_turns seven rel labels star r hd p hn g reads).ge

end CFMPA.Quant.Physical.Tower
#print axioms CFMPA.Quant.Physical.Tower.angular_lower

