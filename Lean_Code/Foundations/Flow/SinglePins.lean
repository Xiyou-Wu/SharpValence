import Lean_Code.Foundations.Flow.SinglePinsPolicy
import Lean_Code.Foundations.Flow.SingleNextWall

noncomputable section
namespace CFMP7.Flow.Wave
open Ball Spokes
open scoped Classical

variable {V : Type} {ball : Ball.Complex V} {src dst : V}

theorem Line.tour {count : ℕ} {pairs : Fin count → V × V} {tail labels}
    (line : Line ball pairs src dst tail labels) :
    DoubleStep.Pins.Tour ball (fun idx => endpoint (pairs idx)) src dst tail labels := by
  have leg {first last mark} (ok : Agrees ball pairs first last mark) :
      DoubleStep.Pins.Leg ball (fun idx => endpoint (pairs idx)) first last mark := by
    cases mark <;> exact ok
  induction line with
  | one ok => exact .one (leg ok)
  | cons ok _ ih => exact .cons (leg ok) ih

namespace Start
variable [Fintype V] [DecidableEq V] {marks : Fin 7 → V} {pick : I → Fin 4 → V}
    (initial : Start ball src dst marks pick)

def pins : DoubleStep.Pins initial.firstMenu.plan where
  atEnd := fun idx => endpoint (initial.frontFrame.pairs idx)
  distinct := fun idx => (initial.frontFrame.active idx).1
  hint := fun _ _ => none

theorem crossed : initial.pins.Crossed := by
  intro tip first second hit also diff
  have common := Frame.Menu.common (menu:=initial.firstMenu) hit also
  exact ⟨false,false,common,fun eq => diff (initial.separate tip first second hit also
    (initial.frontFrame.unique (Prod.ext common eq)))⟩

theorem physical : SinglePins.Physical ball src dst initial.pins := by
  refine ⟨fun path _ => (initial.frontFrame.lines path).tour,initial.frontFrame.active,
    fun idx slot => (open_iff.mp (initial.firstMenu.openAt idx slot)).1,?_,initial.crossed,
    initial.layout.binary,initial.firstMenu.fresh,?_⟩
  · intro idx
    change 0 < ((schedule marks (activeSpokes ball src dst marks) pick).bill idx).2
    rw [Spokes.bill]
    norm_num
  intro idx slot
  have outside := (open_iff.mp (initial.firstMenu.openAt idx slot)).2
  exact ⟨fun eq => outside (.inl (by simp [show initial.firstMenu.pick idx slot = src from eq])),
    fun eq => outside (.inl (by simp [show initial.firstMenu.pick idx slot = dst from eq]))⟩

theorem seed : SinglePins.Seed ball src dst initial.pins :=
  ⟨initial.inj,initial.physical,Spokes.bills marks (activeSpokes ball src dst marks) pick⟩

theorem routes_of_pins {policy : DoubleStep.Pins.Policy V} (start : policy initial.pins)
    (step : SinglePins.Extend ball src dst policy) : SingleRoutes ball src dst :=
  initial.seed.routes (fun _ => start) step

end Start
end CFMP7.Flow.Wave

namespace CFMP7.Flow.SinglePins
open Ball Combinatorics Wave Spokes
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {ball : Ball.Complex V} {rep : V → V3}

def Starts (ball : Ball.Complex V) (src dst : V) :=
  ∀ marks : Fin 7 → V, Function.Injective marks → (∀ idx, face ball src dst (marks idx)) →
    ∃ (pick : I → Fin 4 → V) (initial : Start ball src dst marks pick) (policy : DoubleStep.Pins.Policy V),
      policy initial.pins ∧ Extend ball src dst policy

theorem critical_of_start (qual : Qualified ball)
    (init : ∀ src dst, Nested ball src dst → Longest ball rep src dst → Starts ball src dst) :
    SingleCritical ball rep := by
  intro src dst nested longest
  obtain ⟨marks,inj,faces⟩ := inner_seven qual nested.1.1
  obtain ⟨_,initial,_,start,step⟩ := init src dst nested longest marks inj faces
  exact initial.routes_of_pins start step

theorem critical_of_solid (long : LongConstruction ball) (qual : Qualified ball)
    (init : ∀ src dst, Nested ball src dst → Longest ball rep src dst →
      ∀ marks pick (initial : Start ball src dst marks pick), Solid ball src dst marks pick →
        ∃ policy : DoubleStep.Pins.Policy V, policy initial.pins ∧ Extend ball src dst policy) :
    SingleCritical ball rep := by
  apply critical_of_start qual
  intro src dst nested longest marks inj faces
  obtain ⟨pick,initial,solid⟩ := solid_start long qual inj faces
  exact ⟨pick,initial,init src dst nested longest marks pick initial solid⟩

end CFMP7.Flow.SinglePins

namespace CFMP7.Assembly
open Ball Combinatorics Flow Winding
open scoped Classical

theorem routed_of_single_pins (level : Level) (long : LongConstruction level.ball)
    (single : letI := level.finite; ∀ point, Mesh level.ball point → ∀ src dst,
      Nested level.ball src dst → Longest level.ball point src dst → SinglePins.Starts level.ball src dst)
    (more : letI := level.finite; DoubleStep.DeepCases level.ball) : RoutedLevel level := by
  letI := level.finite
  exact routed_of_double_next level long
    (fun point mesh => SinglePins.critical_of_start level.ok (single point mesh)) more

end CFMP7.Assembly
