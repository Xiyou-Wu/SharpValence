import Lean_Code.Foundations.Assembly.ActualSingle
import Lean_Code.Foundations.Flow.PanelMode
import Lean_Code.Foundations.Geometry.TopOrientRecovery
import Lean_Code.Foundations.Geometry.ExternalAtlas

noncomputable section
namespace CFMP7
open Assembly Combinatorics Combinatorics.StepTower Flow Spec Ball
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}

theorem Assembly.Actual.double_run (src : Stage Q) (seven : Seven P) (rel : Relabel P (Glue.pairing Q))
    (home : src.Cell) (which : Ball.Pair) (inside : Inside src.ball home.val which.1) :
    Ball.Run src.ball (axes home.val which) := by
  obtain ⟨prev,base,axis,split,initial,init⟩ := SeedPanel.start seven rel src home which inside
  exact init.run (StepTower.high seven rel)

theorem Assembly.Actual.double (src : Stage Q) (seven : Seven P) (rel : Relabel P (Glue.pairing Q)) :
    DoubleExceptions src.ball := by
  intro block mem which inside _
  exact Actual.double_run src seven rel ⟨block,mem⟩ which inside

theorem Assembly.Actual.controlled (src : Stage Q) (seven : Seven P) (rel : Relabel P (Glue.pairing Q)) :
    Ball.Controlled src.ball (Actual.points src) :=
  Actual.control_of_double src seven rel (Actual.double src seven rel)

theorem marked_full : Spec.Full := by
  intro Tiles _ _ pairing orient seven
  apply (realized_iff_closed orient).mpr
  obtain ⟨oriented,numbering,compat⟩ := orient
  let rel : Relabel pairing (Glue.pairing oriented) := ⟨numbering,compat⟩
  exact Actual.closed seven rel fun index base =>
    ⟨_,Actual.controlled (Actual.raw seven rel index base) seven rel⟩

theorem cfmp7 : Spec.Partial := partial_of_full marked_full

theorem original_core [Nonempty T] {Space : Type} [TopologicalSpace Space] [T2Space Space]
    {target : T → Realization.Gram} {cut : Realization.Compatible P target} {out : Realization.Pieces target → Space}
    (data : External.Presentation cut out) (orient : TopOrient.Orientation Space) (seven : Seven P) :
    data.RealizedOn :=
  data.of_realized (marked_full T P (TopOrient.from_external data orient).2.1 seven)

end CFMP7
