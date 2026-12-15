import Lean_Code.Foundations.Descent.AmbientProper

/-! Initial data for continuation from local closed half-ball charts. -/
noncomputable section
namespace CFMPA.Development
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Metric

def Good {Z : Type} [MetricSpace Z] (r : ℝ) (x : Model) (f : Model → Z) : Prop :=
  BijOn f (ball x r) (ball (f x) r) ∧
  ∀ u ∈ ball x r, ∀ v ∈ ball x r, dist (f u) (f v) = dist u v

structure Double {Y Z : Type} [MetricSpace Y] [MetricSpace Z] (bd : Set Y) (i : Y → Z) : Prop where
  iso : Isometry i
  chart : ∀ t : Z, ∃ (r : ℝ) (x : Model) (f : Model → Z), 0 < r ∧ Good r x f ∧ f x = t
  inside : ∀ y ∉ bd, Set.range i ∈ 𝓝 (i y)
  wall : ∀ y ∈ bd, ∃ (r : ℝ) (x : Model) (f : Model → Z), 0 < r ∧ Good r x f ∧ f x = i y ∧
    ∀ u ∈ ball x r, (f u ∈ Set.range i ↔ 0 ≤ u.pt.val 3) ∧ (f u ∈ i '' bd ↔ u.pt.val 3 = 0)

end CFMPA.Development
