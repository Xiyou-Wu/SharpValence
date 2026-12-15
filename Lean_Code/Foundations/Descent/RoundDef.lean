import Lean_Code.Foundations.Shared.Spec
namespace CFMP7.Descent
open Set Spec Realization Real
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}
def Round (c : Compatible P G) (x : Glued c) : Prop :=
  ∃ (r : ℝ) (U : Set (Glued c)) (φ : Glued c → V4),
    0 < r ∧ IsOpen U ∧ x ∈ U ∧ φ x = ![1,0,0,0] ∧
    BijOn φ U (modelBall (x ∈ boundary c) r) ∧
    (∀ z ∈ U, z ∈ boundary c ↔ x ∈ boundary c ∧ φ z 3 = 0) ∧
    (∀ t (y : Piece (G t)), point c t y ∈ U →
      ∃ W : Set (Piece (G t)), IsOpen W ∧ y ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, -lorentz (φ (point c t a)) (φ (point c t b)) =
        distCosh (G t) a.val b.val) ∧
    ∀ s : ℝ, 0 < s → s < r → ∃ K : Set (Glued c),
      IsCompact K ∧ K ⊆ U ∧ ∀ z ∈ U, φ z 0 ≤ cosh s → z ∈ K


end CFMP7.Descent
