import Lean_Code.Foundations.Flow.RiseModeBase
import Lean_Code.Foundations.Flow.SingleNextTicket

noncomputable section
namespace CFMP7.Flow.ShellRoute.Display
open Ball Combinatorics Combinatorics.StepTower DoubleStep
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux src : Stage Q}
  {step : Stage.Rise prev aux} {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan}

private theorem face_fraction {row : Row} (ok : Wave.regular row) (flip : Bool) :
    0 < fraction row (highSlot flip) := by
  have price := Wave.tariff ok (highSlot flip)
  rw [if_neg (show ¬ highSlot flip < 2 by cases flip <;> decide)] at price
  exact mul_pos (rate_bounds row).1 (inv_pos.mpr (lt_of_lt_of_le (by norm_num) price))

private theorem meets_of_mode {port : plan.Port} {rev : Bool} (ok : Wave.regular (plan.row port.1))
    (mode : pins.mode port = some rev) : pins.Meets port rev := by
  have free : freeTip (plan.row port.1) port.2 (pins.hint port.1 port.2) = none := by
    cases row : plan.row port.1 <;> first | rfl | rw [row] at ok; contradiction
  rw [Pins.mode,free] at mode
  split at mode
  · rename_i met
    exact (Option.some.inj mode) ▸ met
  split at mode
  · rename_i met
    exact (Option.some.inj mode) ▸ met
  contradiction

theorem honest (view : Display src step pins) (large : ∀ axis, 7 ≤ target Q axis)
    (safe : view.chart.Safe) (loaded : ∀ idx, 0 < (plan.bill idx).2)
    (regular : ∀ idx, Wave.regular (plan.row idx)) : view.Honest := by
  have paid (idx : Fin plan.n) (flip : Bool) : value (plan.inlet (idx,highSlot flip)) ≠ 0 :=
    (mul_pos (loaded idx) (face_fraction (regular idx) flip)).ne'
  intro key flip rev
  have hit : plan.hits (plan.lands (key,highSlot flip)) (key,highSlot flip) := ⟨rfl,paid key flip⟩
  rw [adjacent_of_paid hit]
  constructor
  · intro mode
    exact view.partner_of_meets large hit (meets_of_mode (regular key) mode)
  rintro ⟨other,side,back,ne,wall,common⟩
  have same : plan.dst other (highSlot side) = plan.dst key (highSlot flip) := by
    rw [view.lands,view.lands,view.place.read_eq large,view.chart.high,view.chart.high,wall]
  have also : plan.hits (plan.lands (key,highSlot flip)) (other,highSlot side) := ⟨same,paid other side⟩
  have diff : (key,highSlot flip) ≠ (other,highSlot side) := fun eq => ne (congrArg Prod.fst eq)
  exact (view.shared_end large safe hit also diff (rev := rev) (back := back) common).2

theorem Honest.end_side {view : Display src step pins} (honest : view.Honest)
    (key : Fin plan.n) (flip rev : Bool) :
    let pair := Flow.ends (DoubleStep.attach (pins.adjacent key (highSlot flip)))
    (if rev then pair.2 else pair.1) = if view.Partner key flip rev then .M else .S := by
  rw [← honest key flip rev]
  cases rev <;> cases pins.adjacent key (highSlot flip) with
  | none => simp [DoubleStep.attach,Flow.ends]
  | some side => cases side <;> simp [DoubleStep.attach,Flow.ends]

end CFMP7.Flow.ShellRoute.Display
