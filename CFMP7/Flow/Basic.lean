import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace CFMP7.Flow
open Finset
noncomputable section

/-- Count actual occurrences, with no cancellation between opposite directions. -/
def through {α Path : Type} [DecidableEq α] [Fintype Path]
    (mid : Path → List α) (w : Path → ℝ) (i : α) : ℝ :=
  ∑ p, w p * ((mid p).count i : ℝ)

/-- The two inequalities in (3). The ten initial vertices are outside I. -/
def Budget {α : Type} (I : Finset α) (μ : α → ℝ) : Prop :=
  (∑ i ∈ I, μ i ^ 2) ≤ 9.780 * ((3/4:ℝ)^2 + (3/5:ℝ)^2) + 4 * 3.089 * (1/8:ℝ)^2 ∧
  ∀ i ∈ I, μ i ≤ 0.26

/-- In a single star the seven initial vertices are included. -/
def SingleBudget {α : Type} (I : Finset α) (μ : α → ℝ) : Prop :=
  (∑ i ∈ I, μ i ^ 2) < 3.2/7 ∧ ∀ i ∈ I, μ i ≤ 1/7

end
end CFMP7.Flow
