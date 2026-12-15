import Lean_Code.Foundations.Flow.SeedSpokesStart
import Lean_Code.Foundations.Flow.SinglePins

noncomputable section
namespace CFMP7.Flow.ShellRoute.SeedSpokes
open Ball Combinatorics Combinatorics.StepTower Wave Spokes Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {P : Realization.Pairing T}
  {src prev aux : Stage Q} {x y : src.V} {marks : Fin 7 → src.V}

theorem safe_of_binary {step : Stage.Rise prev aux} {batch : Batch src.V} {plan : Schedule batch}
    {pins : DoubleStep.Pins plan} (view : Display src step pins) (binary : plan.Binary)
    (full : ∀ port, value (plan.inlet port) ≠ 0) : view.chart.Safe := by
  have hit {key other : Fin plan.n} {left right : Bool}
      (same : view.chart.wall key left = view.chart.wall other right) :
      plan.hits (plan.dst key (highSlot left)) (other,highSlot right) := by
    refine ⟨?_,full _⟩
    change plan.dst other (highSlot right) = plan.dst key (highSlot left)
    rw [view.lands,view.lands,Chart.read,Chart.read,view.chart.high,view.chart.high,same]
  have joint {key other : Fin plan.n} {left right : Bool} (ne : key ≠ other)
      (same : view.chart.wall key left = view.chart.wall other right) :=
    binary _ (key,highSlot left) (other,highSlot right) ⟨rfl,full _⟩ (hit same)
      (fun eq => ne (congrArg Prod.fst eq))
  constructor
  · intro key other left right ne same _ _
    exact (joint ne same).1
  intro key other thirdKey left right thirdSide ne same more
  exact ((joint ne same).2 _ (hit more)).imp (congrArg Prod.fst) (congrArg Prod.fst)

variable [DecidableEq src.V]

namespace Seed
variable (seed : Seed src prev x y marks) (step : Stage.Rise prev aux)

include seed in
theorem covered : ({x,y} : Set src.V) ⊆ prev.overlap src ∧
    ∀ point ∈ support (sevenBatch marks).mid (sevenBatch marks).w, point ∈ prev.overlap src := by
  constructor
  · rintro point (rfl|mem)
    · exact seed.seen.1
    exact (Set.mem_singleton_iff.mp mem).symm ▸ seed.seen.2
  rw [seven_support]
  intro point mem
  obtain ⟨idx,_,rfl⟩ := mem_image.mp mem
  exact seed.overlap.2.2 idx

def display : Display src step (seed.start step).pins where
  chart := seed.chart step
  place := seed.place step
  lands key slot := congrFun (seed.lands step key) slot

omit [DecidableEq src.V] in
theorem safe : (seed.chart step).Safe :=
  safe_of_binary (seed.display step) (seed.start step).layout.binary (seed.start step).full

end Seed

theorem firstRound (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    (inside : inner src.ball x y) (inj : Function.Injective marks)
    (faces : ∀ idx, face src.ball x y (marks idx)) :
    ∃ prev : Stage Q, SeedStar.Single prev.ball (prev.recenter src x) (prev.recenter src y) ∧
      (({x,y} : Set src.V) ⊆ prev.overlap src ∧
        ∀ point ∈ support (sevenBatch marks).mid (sevenBatch marks).w, point ∈ prev.overlap src) ∧
      ∀ {aux : Stage Q} (step : Stage.Rise prev aux),
        ∃ (pick : Spokes.I → Fin 4 → src.V) (initial : Start src.ball x y marks pick)
          (view : Display src step initial.pins), view.chart.Safe ∧
          (∀ key, initial.firstMenu.plan.row key = .two .N .N) ∧ SinglePins.Seed src.ball x y initial.pins := by
  obtain ⟨prev,⟨seed⟩⟩ := single seven rel inside inj faces
  refine ⟨prev,?_,seed.covered,?_⟩
  · rw [(seed.axis.swap.ends seed.large).1,(seed.axis.swap.ends seed.large).2]
    exact seed.star
  intro aux step
  exact ⟨_,seed.start step,seed.display step,seed.safe step,fun _ => rfl,(seed.start step).seed⟩

end CFMP7.Flow.ShellRoute.SeedSpokes
