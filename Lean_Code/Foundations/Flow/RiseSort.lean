import Lean_Code.Foundations.Flow.RisePrivate
import Lean_Code.Foundations.Flow.RisePrice
import Lean_Code.Foundations.Flow.RisePolicy

noncomputable section
namespace CFMP7.Flow.ShellRoute.Display
open Ball Combinatorics Combinatorics.StepTower DoubleStep
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux src : Stage Q}
  {step : Stage.Rise prev aux} {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan}
  (view : Display src step pins) (large : ∀ axis, 7 ≤ target Q axis)

theorem private_kind (key : Key src pins) (small : (source src pins key).2 < 2) :
    kind (pins.tariff src.ball key) = .N := by
  rw [(source_data key).2.2,Pins.quote,if_pos small]
  split <;> rfl

include large in
theorem private_sorted (safe : view.chart.Safe) (honest : view.Honest) (binary : plan.Binary)
    (loaded : ∀ idx, 0 < (plan.bill idx).2) (key : Key src pins) (small : (source src pins key).2 < 2) :
    view.Sorted key := by
  refine ⟨view.neighbor key small,view.neighbor_injective key small,view.neighbor_outer key small,?_⟩
  intro flip other base hit
  let port := source src pins key
  have eq := priced_private binary loaded key small
  by_cases two : sectors (plan.row port.1) = 2
  · rw [eq,if_pos two]
    obtain ⟨own,wall⟩ := view.private_two key small two
    cases flip
    · have bound := ((view.tip_mem_iff key other).mp (hit.symm ▸ own)).2
      exact (private_kind other bound).symm
    exact (honest.at_wall large safe key other _ base (hit.trans wall)).symm
  have three : sectors (plan.row port.1) = 3 := by
    cases he : plan.row port.1 <;> rw [he] at two <;> first | rfl | exact (two rfl).elim
  rw [eq,if_neg two]
  have classified := honest.at_wall large safe key other flip base
    (view.private_three_hit key small three flip other hit)
  cases flip <;> exact classified.symm

end CFMP7.Flow.ShellRoute.Display
