import Lean_Code.Proofs.Local.AreaChart
import Lean_Code.Proofs.Hessian.DirMatch

/-! R2 Lemma 7.2. The finite area measure obtained from the deck action
and the covering map, without choosing a fundamental polygon. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane MeasureTheory

theorem dir_measure {Γ Y : Type} [Group Γ] [MulAction Γ H] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (h : Action Γ) (p : XY → Y)
    (hp : IsCoveringMap (fun x : H => p x.val))
    (hs : ∀ y, ∃ z : H, p z.val = y)
    (group : ∀ z w : H, p z.val = p w.val ↔ ∃ γ : Γ, γ • z = w) :
    ∃ μ : Measure Y, IsFiniteMeasure μ ∧ IsometricProjection μ p {z | 0 < z.2} := by
  apply measure_charts p hp hs _ (quotient_compact h p hp hs group)
  intro u v
  exact area_match h p group

end CFMPA.Dir
