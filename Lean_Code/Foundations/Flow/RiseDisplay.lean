import Lean_Code.Foundations.Flow.RiseRead

noncomputable section
namespace CFMP7.Flow.ShellRoute
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion DoubleStep
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux src later : Stage Q}
  {step : Stage.Rise prev aux} {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan}

structure Display (src : Stage Q) (step : Stage.Rise prev aux) {batch : Batch src.V}
    {plan : Schedule batch} (pins : Pins plan) where
  chart : Chart step plan.row
  place : Placed chart (src := src) pins.atEnd
  lands : ∀ key slot, plan.dst key slot = chart.read src key slot

abbrev Key (src : Stage Q) {batch : Batch src.V} {plan : Schedule batch} (pins : Pins plan) :=
  Fin (pins.size src.ball)

def source (src : Stage Q) {batch : Batch src.V} {plan : Schedule batch} (pins : Pins plan)
    (key : Key src pins) : plan.Port := (pins.specification src.ball key).2.choose

def dir (src : Stage Q) {batch : Batch src.V} {plan : Schedule batch} (pins : Pins plan)
    (key : Key src pins) := (pins.specification src.ball key).2.choose_spec.2.choose

theorem source_data (key : Key src pins) :
    plan.hits (pins.point src.ball key).2 (source src pins key) ∧
    pins.atEnd (source src pins key).1 (dir src pins key) = (pins.point src.ball key).1 ∧
    pins.tariff src.ball key = pins.quote (source src pins key) (dir src pins key) :=
  ⟨(pins.specification src.ball key).2.choose_spec.1,
    (pins.specification src.ball key).2.choose_spec.2.choose_spec,rfl⟩

namespace Display
variable (view : Display src step pins) (large : ∀ axis, 7 ≤ target Q axis) (key : Key src pins)

def base : aux.V := step.inc (view.place.vertex (source src pins key).1 (dir src pins key))

def tip : aux.V := view.chart.landing (source src pins key).1 (source src pins key).2

theorem old : view.base key ∈ Set.range step.inc := ⟨_,rfl⟩

theorem fresh : view.tip key ∉ Set.range step.inc := (view.chart.data _ _).1

theorem radial : rim aux.ball (view.base key) (view.tip key) :=
  ((view.chart.data _ _).2.2 _ (view.place.vertex_mem _ _)).1

theorem count : valence aux.ball (view.base key) (view.tip key) = sectors (pins.tariff src.ball key) := by
  have eq := ((view.chart.data (source src pins key).1 (source src pins key).2).2.2 _
    (view.place.vertex_mem _ (dir src pins key))).2
  refine eq.trans ?_
  rw [(source_data key).2.2,Pins.quote]
  split_ifs <;> rfl

include large in
theorem projection : src.Follows aux (pins.point src.ball key).1 (pins.point src.ball key).2
    (view.base key) (view.tip key) := by
  obtain ⟨hit,eq,_⟩ := source_data key
  have mapped := (view.place.read_ok large (source src pins key).1 (source src pins key).2).2.2.2
    (dir src pins key)
  rw [← view.lands,eq] at mapped
  rw [← hit.1]
  exact mapped

def axis : I aux.ball := edgeIndex (view.radial key)

theorem order : (view.base key = A (view.axis key) ∧ view.tip key = Expansion.B (view.axis key)) ∨
    (view.base key = Expansion.B (view.axis key) ∧ view.tip key = A (view.axis key)) :=
  cover (view.radial key)

include large in
theorem inj : Function.Injective view.axis := by
  intro one two eq
  have before := view.order one
  rw [eq] at before
  have after := view.order two
  have diff : view.base one ≠ view.tip two := fun he => view.fresh two (he ▸ view.old one)
  have same : view.base one = view.base two ∧ view.tip one = view.tip two := by grind
  have first := (view.projection large one).ends large
  have second := (view.projection large two).ends large
  apply pins.unique src.ball
  exact Prod.ext (by rw [← first.1,← second.1,same.1]) (by rw [← first.2,← second.2,same.2])

variable (next : Stage.Rise aux later) (turn : Key src pins → Bool)

def rechart (large : ∀ axis, 7 ≤ target Q axis) (next : Stage.Rise aux later)
    (turn : Key src pins → Bool) : Chart next (pins.tariff src.ball) where
  site := view.axis
  turn := turn
  unique := view.inj large
  price idx := by
    have price := view.count idx
    rcases view.order idx with ⟨one,two⟩|⟨one,two⟩ <;> rw [one,two] at price
    · exact price
    exact Collar.reverse.trans price

def replace (large : ∀ axis, 7 ≤ target Q axis) (next : Stage.Rise aux later)
    (turn : Key src pins → Bool) : Placed (view.rechart large next turn) (src := src) (pins.keyEnd src.ball) where
  vertex idx flag := if flag then view.tip idx else view.base idx
  along idx := view.projection large idx
  inside idx := (pins.specification src.ball idx).1
  order idx := view.order idx

theorem active (idx : Key src pins) :
    (view.replace large next turn).vertex idx false ∈ Set.range step.inc ∧
    (view.replace large next turn).vertex idx true ∉ Set.range step.inc :=
  ⟨view.old idx,view.fresh idx⟩

end Display
end CFMP7.Flow.ShellRoute
