import Lean_Code.Interfaces.CyclicSetup
import Lean_Code.Proofs.Volume.RadialAverage
import Lean_Code.Proofs.Quant.CycleLaw

/-! R2 §8, lines 1888–1923. Two equally distributed cyclic d-spoke
flows on actual expanding spheres give the width of the same annulus. -/
noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis CFMPA.LengthBudget CFMPA.Cover.Layers CFMPA.Descent.Actual
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] [Nonempty T]

theorem cyclic_upper (P : Pairing T) (h : Review.NoReturn P) (seven : Seven P)
    {L : Spec.Edge P → ℝ} (g : Geometry P L) (e : Spec.Edge P) :
    degree P e * L e ≤ 1687904/66975 ∧ degree P e * L e < 25.21 := by
  obtain ⟨u,rfl⟩ := onto P e
  obtain ⟨B,r,w,D,fr,n,t,a,p,ed,el,hn,_,reads,lift⟩ := cyclic_setup P h seven g u
  obtain ⟨K,hK,k⟩ := finite_lengths (t := t) P (fun z => (base z).1) reads
  rw [← ed,← el]
  exact a.double.upper p hn hK lift.layers (fun l x => k _ _ (lift.links l x))
    (fun s i => a.old s _) a.total_bound a.max_bound a.separate

end CFMPA.Quant.Physical.Cycle
#print axioms CFMPA.Quant.Physical.Cycle.cyclic_upper
