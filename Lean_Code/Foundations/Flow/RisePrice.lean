import Lean_Code.Foundations.Flow.RiseContract
import Lean_Code.Foundations.Flow.RiseModeBase

noncomputable section
namespace CFMP7.Flow.ShellRoute
open Ball Combinatorics Combinatorics.StepTower DoubleStep
open scoped Classical
attribute [local instance] Stage.finite Stage.live

def letter (mode : Option Bool) (rev : Bool) : Side := if mode = some rev then .M else .S

private theorem private_rule (row : Row) (slot : Fin 4) (small : slot < 2) (rev : Bool)
    (first last : Option Bool) (solo : row = .single ∨ row = .nearFrozen → first = none) :
    let both := jointAt row slot first last
    let price := if rev then secondRow both else firstRow both
    let flag := decide (slot = 1) ^^ reversed row
    price = if sectors row = 2 then
      .two .N (letter (if flag then last else first) rev) else .two (letter first rev) (letter last rev) := by
  have ends_eq (mode : Option Bool) : ends (attach mode) = (letter mode false,letter mode true) := by
    rcases mode with _|(_|_) <;> rfl
  intro both price flag
  have casesSlot : slot = 0 ∨ slot = 1 := by omega
  dsimp only [price,both,flag]
  cases row <;> try specialize solo (by first | exact .inl rfl | exact .inr rfl)
  all_goals try subst first
  all_goals rcases casesSlot with rfl|rfl <;> cases rev <;>
    simp [firstRow,secondRow,sides,jointAt,ends_eq,sectors,reversed] <;> rfl

variable {V : Type} {bag : Batch V} {sched : Schedule bag} (markers : Pins sched)

private theorem quiet (binary : sched.Binary) (loaded : ∀ idx, 0 < (sched.bill idx).2)
    (idx : Fin sched.n) (price : sched.row idx = .single ∨ sched.row idx = .nearFrozen) :
    markers.adjacent idx 2 = none := by
  let port : sched.Port := (idx,2)
  have cost_eq : cost (sched.row idx) 2 = 3.816 := by rcases price with he|he <;> rw [he] <;> rfl
  have hit : sched.hits (sched.lands port) port := by
    refine ⟨rfl,?_⟩
    change (sched.bill idx).2 * (rate (sched.row idx) * (cost (sched.row idx) 2)⁻¹) ≠ 0
    rw [cost_eq]
    exact (mul_pos (loaded idx) (mul_pos (rate_bounds _).1 (by norm_num))).ne'
  have only : ∀ test, sched.hits (sched.lands port) test → test = port := by
    intro test paid
    by_contra ne
    have high : 4.670 ≤ factor (sched.inlet port) := by
      rcases (binary _ _ _ hit paid (Ne.symm ne)).1 with ⟨side,hc,_⟩|⟨side,_,hc⟩
      · exact (D_pos side).2.1.trans hc
      exact (D_pos side).2.2.trans hc
    change 4.670 ≤ cost (sched.row idx) 2 at high
    rw [cost_eq] at high
    norm_num at high
  have eq := Pins.free_mode (pins := markers) hit only
  change markers.mode (idx,2) = freeTip (sched.row idx) 2 (markers.hint idx 2) at eq
  rw [Pins.adjacent]
  rcases price with he|he <;> rw [he] at eq ⊢ <;> exact eq

variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux src : Stage Q}
  {step : Stage.Rise prev aux} {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan}

theorem priced_private (binary : plan.Binary) (loaded : ∀ idx, 0 < (plan.bill idx).2)
    (key : Key src pins) (small : (source src pins key).2 < 2) :
    let port := source src pins key
    let flag := decide (port.2 = 1) ^^ reversed (plan.row port.1)
    let code := fun side => letter (pins.adjacent port.1 (highSlot side)) (dir src pins key)
    pins.tariff src.ball key = if sectors (plan.row port.1) = 2 then
      .two .N (code flag) else .two (code false) (code true) := by
  intro port flag code
  have eq := private_rule (plan.row port.1) port.2 small (dir src pins key)
    (pins.adjacent port.1 2) (pins.adjacent port.1 3) (quiet pins binary loaded port.1)
  rw [(source_data key).2.2,Pins.quote,if_pos small]
  refine eq.trans ?_
  change (if sectors (plan.row port.1) = 2 then Row.two .N
    (letter (if flag then pins.adjacent port.1 3 else pins.adjacent port.1 2) (dir src pins key))
    else .two (code false) (code true)) = _
  cases flag <;> rfl

namespace Display
variable {view : Display src step pins} (large : ∀ axis, 7 ≤ target Q axis)

include large in
theorem Honest.at_wall (honest : view.Honest) (safe : view.chart.Safe)
    (key other : Key src pins) (flip : Bool) (base : view.base other = view.base key)
    (tip : view.tip other = view.chart.landing (source src pins key).1 (highSlot flip)) :
    kind (pins.tariff src.ball other) =
      letter (pins.adjacent (source src pins key).1 (highSlot flip)) (dir src pins key) := by
  let first := source src pins key
  let second := source src pins other
  have face : ¬ second.2 < 2 := by
    intro small
    rw [view.chart.high] at tip
    exact step.layer.apart _ _ (view.chart.own second.1 small) _ tip
  let side := decide (second.2 = 3)
  have slot : second.2 = highSlot side := Chart.large face
  have same : view.chart.wall second.1 side = view.chart.wall first.1 flip := by
    apply step.layer.r.injective
    rw [← view.chart.high,← view.chart.high,← slot]
    exact tip
  have cost := honest.tariff_face large safe other (port:=second) (rev:=dir src pins other)
    ⟨(source_data other).1,_,(source_data other).2.1⟩ (source_data other).2.1 slot
  have common : pins.atEnd second.1 (dir src pins other) = pins.atEnd first.1 (dir src pins key) := by
    apply src.liftVertex_injective large
    rw [view.place.carried,view.place.carried,step.inc.injective base]
  have iff : view.Partner second.1 side (dir src pins other) ↔ view.Partner first.1 flip (dir src pins key) := by
    by_cases eq : second.1 = first.1
    · rw [eq] at same common ⊢
      have rev : dir src pins other = dir src pins key := Pins.same_dir (pins:=pins)
        (port:=first) common
      rw [rev,view.chart.wall_inj _ same]
    exact ⟨fun _ => ⟨_,_,_,Ne.symm eq,same.symm,common.symm⟩,fun _ => ⟨_,_,_,eq,same,common⟩⟩
  rw [cost,letter]
  by_cases yes : view.Partner second.1 side (dir src pins other)
  · rw [if_pos yes,if_pos ((honest _ _ _).mpr (iff.mp yes))]; rfl
  rw [if_neg yes,if_neg (fun he => yes (iff.mpr ((honest _ _ _).mp he)))]; rfl

end Display
end CFMP7.Flow.ShellRoute
