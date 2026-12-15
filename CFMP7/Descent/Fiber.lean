import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Choose

/-! R1 §7. Topological descent on a connected component. -/

namespace CFMP7.Descent

/-- Fiberwise invariant data descend uniquely, including arbitrary repeated
occurrences of a label. The source and target need not be finite. -/
theorem descend {X Y Γ V : Type*} (q : X → Y) (surj : Function.Surjective q)
    (act : Γ → X → X) (trans : ∀ x y, q x = q y → ∃ g, act g x = y)
    (l : X → V) (inv : ∀ g x, l (act g x) = l x) :
    ∃! L : Y → V, ∀ x, L (q x) = l x := by
  choose s hs using surj
  refine ⟨l ∘ s, fun x => ?_, fun f hf => funext fun y => ?_⟩
  · obtain ⟨g, hg⟩ := trans (s (q x)) x (hs _)
    exact (inv g _).symm.trans (congrArg l hg)
  · exact (congrArg f (hs y)).symm.trans (hf _)

theorem length_descent {X Y Γ : Type*} (q : X → Y) (surj : Function.Surjective q)
    (act : Γ → X → X) (trans : ∀ x y, q x = q y → ∃ g, act g x = y)
    (l : X → ℝ) (inv : ∀ g x, l (act g x) = l x) :
    ∃! L : Y → ℝ, ∀ x, L (q x) = l x :=
  descend q surj act trans l inv

end CFMP7.Descent
