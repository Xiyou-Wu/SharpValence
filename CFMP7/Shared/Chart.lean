import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace CFMP7.Spec
open Set
abbrev V4 := Fin 4 → ℝ

def lorentz (x y : V4) : ℝ := -(x 0 * y 0) + x 1*y 1 + x 2*y 2 + x 3*y 3

def modelBall (half : Prop) (r : ℝ) : Set V4 :=
  {u | lorentz u u = -1 ∧ 0 < u 0 ∧ u 0 < Real.cosh r ∧ (half → 0 ≤ u 3)}

def LocalChart {X : Type} [MetricSpace X] (bd : Set X) (x : X) : Prop :=
  ∃ (r : ℝ) (φ : X → V4), 0 < r ∧ φ x = ![1,0,0,0] ∧
    BijOn φ (Metric.ball x r) (modelBall (x ∈ bd) r) ∧
    (∀ y ∈ Metric.ball x r, y ∈ bd ↔ x ∈ bd ∧ φ y 3 = 0) ∧
    ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      Real.cosh (dist y z) = -lorentz (φ y) (φ z)

def FiniteVolume (X : Type) [MetricSpace X] : Prop :=
  ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (x : Fin n → X) (r : Fin n → ℝ),
    (∀ i, 0 < r i ∧ r i < ε) ∧ (∀ y, ∃ i, y ∈ Metric.ball (x i) (r i)) ∧
    (∑ i, (2 * r i)^3) ≤ C

end CFMP7.Spec
