import Lean_Code.Foundations.Assembly.Canonical
import Lean_Code.Foundations.Assembly.Regular
import Lean_Code.Foundations.Geometry.Concentric

namespace CFMP7
open Assembly Descent.Rigidity Spec

/-- Two blocks with two faces of one block glued to each other. -/
theorem self_glued_closed :
    let P := Glue.pairing Example.selfPair
    Orientable P ∧ Seven P ∧ ∃ X : Spec.Edge P → ℝ, Closed P X ∧
      ∃ hp : ∀ i, 1 < X i, Marked (Realization.gramOf_compatible (Spec.edgeMap P) X hp) := by
  refine ⟨oriented_input _,Combinatorics.self_accepted,
    Regular.uniform _ (d := 12) (by decide) ?_⟩
  intro x
  rw [Combinatorics.Oriented.degree_eq, Example.self_twelve]

/-- Joint reduction with the frame existence lemma discharged.
The additional propositions are obligations, not instances. -/
theorem marked_pair_of_inputs (pack : Winding.EuclideanPacking)
    (layers : Flow.AvailableLayers) (movie : Movies) (dc : DiskCharts) (rad : Radial)
    (towers : Towers) (rig : BKM) (glue : Gluing) : Spec.Full ∧ Spec.Partial :=
  reduction pack layers Ball.frames_exist movie dc rad towers rig glue

theorem marked_pair_of_canonical (pack : Winding.EuclideanPacking)
    (layers : Flow.AvailableLayers) (movie : Movies) (dc : DiskCharts) (rad : Radial)
    (ex : Exhausts) (en : EndsExist) (rig : BKM) (glue : Gluing) : Spec.Full ∧ Spec.Partial :=
  marked_pair_of_inputs pack layers movie dc rad (towers_of_canonical ex en) rig glue

end CFMP7
