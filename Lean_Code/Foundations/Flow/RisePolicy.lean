import Lean_Code.Foundations.Flow.RiseOptions
import Lean_Code.Foundations.Flow.RisePair
import Lean_Code.Foundations.Flow.RiseMode

noncomputable section
namespace CFMP7.Flow.ShellRoute
open Ball Combinatorics Combinatorics.StepTower DoubleStep Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux src later : Stage Q}
  {step : Stage.Rise prev aux} {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan}
  (large : ∀ axis, 7 ≤ target Q axis)

theorem Display.safe_next (view : Display src step pins) (next : Stage.Rise aux later)
    (sorted : ∀ key, view.Sorted key) :
    ∃ turn, (view.rechart large next turn).Safe := by
  choose turn sides using fun key => (sorted key).turn next
  let chart := view.rechart large next turn
  let place := view.replace large next turn
  have active := view.active large next turn
  have acceptsBoth (key other : Key src pins) (left right : Bool) (ne : key ≠ other)
      (hit : chart.wall key left = chart.wall other right) :
      accepts (pins.tariff src.ball key) left (pins.tariff src.ball other) := by
    obtain ⟨point,base,_,allow⟩ := sides key left
    exact allow other (place.wall_collision active ne hit).1.symm (place.wall_opposite active ne hit base).symm
  exact ⟨turn,fun key other left right ne hit _ _ =>
    (acceptsBoth key other left right ne hit).bid_pair (acceptsBoth other key right left ne.symm hit.symm),
    place.pair active⟩

variable [DecidableEq src.V]

def board (src : Stage Q) [DecidableEq src.V] (avoid : Set src.V) : Pins.Policy src.V :=
  fun {batch} {plan} pins => ∃ (prev aux : Stage Q) (step : Stage.Rise prev aux)
    (view : Display src step pins), view.chart.Safe ∧ covered src prev avoid batch ∧
    ((∀ idx, Wave.regular (plan.row idx)) ∨ view.Honest)

def Sorts (src : Stage Q) := ∀ {prev aux : Stage Q} {step : Stage.Rise prev aux}
    {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan} (view : Display src step pins),
    view.chart.Safe → view.Honest → plan.Binary → (∀ idx, 0 < (plan.bill idx).2) →
    ∀ key, view.Sorted key

include large in
theorem advance (sorts : Sorts src) {avoid : Set src.V} (initial : board src avoid pins)
    (binary : plan.Binary) (loaded : ∀ idx, 0 < (plan.bill idx).2) (hw : ∀ path, 0 ≤ batch.w path) :
    ∃ choices : pins.Choices src.ball, SinglePins.Via src.ball pins choices ∧
      (∀ key slot, choices key slot ∉ avoid ∧ choices key slot ∉ support plan.next.mid plan.next.w) ∧
      SinglePins.Joint src.ball pins choices ∧ ∀ turns, board src avoid (pins.child src.ball turns choices) := by
  obtain ⟨prev,aux,step,view,safe,seen,regular⟩ := initial
  have modes : view.Honest := regular.elim (view.honest large safe loaded) id
  obtain ⟨later,⟨next⟩⟩ := aux.rise large
  obtain ⟨turn,ok⟩ := view.safe_next large next (sorts view safe modes binary loaded)
  obtain ⟨via,off,joint,after⟩ := view.schedule large next turn seen hw ok
  refine ⟨_,via,off,joint,fun turns => ?_⟩
  obtain ⟨result,fits,regular',covered'⟩ := after turns
  exact ⟨aux,later,next,result,fits,covered',.inl regular'⟩

include large in
theorem single_extend (sorts : Sorts src) (left right : src.V) :
    SinglePins.Extend src.ball left right (board src {left,right}) := by
  intro batch plan pins physical hw _ initial _
  obtain ⟨choices,via,off,joint,after⟩ := advance large sorts initial physical.binary physical.loaded hw
  exact ⟨choices,via,fun key slot => ⟨fun eq => (off key slot).1 (.inl eq),
    fun eq => (off key slot).1 (.inr eq),(off key slot).2⟩,joint,after⟩

include large in
theorem double_extend (sorts : Sorts src) (axis : Tet src.V) (split : Split src.V) :
    Pins.Extend src.ball axis split (board src (Set.range axis ∪ ↑(old split))) := by
  intro batch plan pins physical proc front initial _ _
  obtain ⟨choices,via,off,joint,after⟩ := advance large sorts initial front.binary physical.loaded proc.nonneg
  exact ⟨choices,⟨via,fun key slot => ⟨fun mem => (off key slot).1 (.inl mem),
    fun mem => (off key slot).1 (.inr mem),(off key slot).2⟩,joint⟩,fun turns _ => after turns⟩

end CFMP7.Flow.ShellRoute
