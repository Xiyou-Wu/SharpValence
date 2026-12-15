import Lean_Code.Foundations.Descent.AngleLift
import Lean_Code.Foundations.Descent.FluxStepMarked

namespace CFMP7.Descent.Rigidity.WallStep
open LogDisk Real Set

theorem Marked.angle_lift {I : Type} {L M : ℝ} {c b : I → ℂ} {r s : I → ℝ}
    (tr : Marked L M c r b s) {f : ℂ → ℂ} (hf : ContinuousOn f (AngleLift.band L))
    (hn : ∀ z ∈ AngleLift.band L, f z ≠ 0) (agree : EqOn f tr.map (Residue L c r)) :
    ∃ (rev : Bool) (v : ℂ → ℝ), ContinuousOn v (Residue L c r) ∧
      ∀ x y, site x y ∈ Residue L c r →
        site (log ‖tr.map (site x y)‖) (y + v (site x y)) = orient rev (tr.map (site x y)) := by
  apply tr.source.angle_lift_of_extension hf hn agree (fun z hz => (tr.sides z hz).1)
  intro z hz w hw he
  rw [tr.map_eq hz,tr.map_eq hw] at he
  exact congrArg Subtype.val (tr.move.injective (Subtype.ext he))

end CFMP7.Descent.Rigidity.WallStep
