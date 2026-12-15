import Lean_Code.Foundations.Shared.Edges

/-! Local length vectors in the order of slots used by Spec.read. -/
noncomputable section
namespace CFMPA.Global
open CFMP7

def angle (x : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  let v := fun j => Real.cosh (x (Slot.perm (Flags.pick i) j))
  Gram.angle (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

/-- Target for the local analysis. Only the first argument is ordinary. -/
def LocalStrict : Prop :=
  ∀ x y : Fin 6 → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    (∀ i, angle x i ∈ Set.Ioo 0 Real.pi) → x ≠ y →
    0 < ∑ i, (x i - y i) * (angle x i - angle y i)

end CFMPA.Global
