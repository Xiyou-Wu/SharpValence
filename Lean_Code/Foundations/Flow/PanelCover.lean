import Lean_Code.Foundations.Flow.RiseComplete
import Lean_Code.Foundations.Flow.SeedPanel
import Lean_Code.Foundations.Flow.PanelRun

noncomputable section
namespace CFMP7.Flow.SeedPanel.Start
open Ball Combinatorics Combinatorics.StepTower DoubleStep Finset ShellRoute
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {src prev aux : Stage Q}
  {home : src.Cell} {which : Pair} {base : prev.Cell} {axis : Tet prev.V} {split : Split prev.V}
  {initial : Split src.V} (init : Start src home which prev base axis split initial)
include init

theorem seen (point : prev.V) : src.recenter prev point ∈ prev.overlap src :=
  ⟨point,(init.toEmbedded.lifts point).symm⟩

theorem axisSeen (idx : Fin 4) : axes home.val which idx ∈ prev.overlap src := by
  rw [← init.aligned]
  exact init.seen _

theorem oldSeen (point : src.V) (mem : point ∈ old initial) : point ∈ prev.overlap src := by
  rw [init.projected] at mem
  rcases mem_union.mp mem with first | second
  · obtain ⟨idx,_,rfl⟩ := mem_image.mp first
    exact init.seen (split.x idx)
  obtain ⟨idx,_,rfl⟩ := mem_image.mp second
  exact init.seen (split.y idx)

theorem seedCovered : ShellRoute.covered src prev (Set.range (axes home.val which) ∪ ↑(old initial))
    (first src.ball (axes home.val which) initial) := by
  constructor
  · rintro point (⟨idx,rfl⟩|mem)
    · exact init.axisSeen idx
    exact init.oldSeen point mem
  exact fun point mem => init.oldSeen point ((sdiff_eq_empty_iff_subset.mp (seed_support _ _ _)) mem)

theorem finish (large : ∀ edge, 7 ≤ target Q edge) {step : Stage.Rise prev aux}
    {pick : Map4 src.V} {flags : Slot → Bool}
    {pins : Pins (revised src.ball (axes home.val which) initial pick flags)}
    (ordered : pins.atEnd = PanelRun.endpoints src.ball (axes home.val which) initial)
    (view : Display src step pins) (safe : view.chart.Safe) (honest : view.Honest) :
    Ball.Run src.ball (axes home.val which) := by
  apply PanelRun.run init.source.core ordered view safe large init.axisSeen init.oldSeen _
    (double_extend large (sorts src large) (axes home.val which) initial)
  exact ⟨prev,aux,step,view,safe,init.seedCovered,.inr honest⟩

end CFMP7.Flow.SeedPanel.Start
