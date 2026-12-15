import Lean_Code.Foundations.Flow.RiseContract
import Lean_Code.Foundations.Flow.RiseModeBase

noncomputable section
namespace CFMP7.Flow.ShellRoute.Display
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion DoubleStep
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux src : Stage Q}
  {step : Stage.Rise prev aux} {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan}
  (view : Display src step pins) (large : ∀ axis, 7 ≤ target Q axis)

theorem tip_parent (other : Key src pins) {idx : I prev.ball} {point : aux.V}
    {side : F prev.ball} (priv : point ∈ step.layer.L idx)
    (edge : Collar.PortAdj (step.layer.portChain idx) (step.layer.r.d side) point)
    (hit : view.tip other = point) :
    view.chart.site (source src pins other).1 = idx ∧ (source src pins other).2 < 2 ∧
      ∃ back, view.chart.wall (source src pins other).1 back = side := by
  have mem : view.tip other ∈ step.layer.L idx := hit.symm ▸ priv
  unfold tip at mem
  have small : (source src pins other).2 < 2 := by
    by_contra big
    rw [Chart.large big,view.chart.high] at mem
    exact step.layer.apart _ _ mem _ rfl
  have parent := step.layer.separate _ _ _ (view.chart.own _ small) mem
  refine ⟨parent,small,?_⟩
  have wall (flag : Bool) : view.chart.wall (source src pins other).1
      (flag ^^ view.chart.turn (source src pins other).1) = step.side idx flag := by
    simp [Chart.wall,parent]
  rcases step.layer.port_tip_iff.mp edge with ⟨eq,_⟩|⟨eq,_⟩
  · exact ⟨_,(wall false).trans eq.symm⟩
  exact ⟨_,(wall true).trans eq.symm⟩

include large in
theorem tip_allows (safe : view.chart.Safe) (honest : view.Honest) (key : Key src pins)
    {side : Bool} (face : (source src pins key).2 = highSlot side)
    {idx : I prev.ball} {point : aux.V} (priv : point ∈ step.layer.L idx)
    (edge : Collar.PortAdj (step.layer.portChain idx)
      (step.layer.r.d (view.chart.wall (source src pins key).1 side)) point)
    (flip : Bool) (order : flip = true ∨ view.chart.site (source src pins key).1 ≠ idx) :
    view.Allows key flip point := by
  intro other same hit
  obtain ⟨parent,small,back,wall⟩ := view.tip_parent other priv edge hit
  have neutral : kind (pins.tariff src.ball other) = .N := by
    rw [(source_data other).2.2,Pins.quote,if_pos small]
    split <;> rfl
  obtain ⟨paid,start,_⟩ := source_data key
  rw [honest.tariff_face large safe key (port := source src pins key) (rev := dir src pins key)
    ⟨paid,dir src pins key,start⟩ start face]
  split
  · exact neutral
  rename_i alone
  refine ⟨?_,neutral⟩
  by_contra wrong
  have ne : (source src pins key).1 ≠ (source src pins other).1 := by
    intro eq
    exact (order.resolve_left wrong) ((congrArg view.chart.site eq).trans parent)
  exact alone ((view.partner_iff_vertex large _ _ _).mpr
    ⟨_,back,dir src pins other,ne,wall.symm,step.inc.injective same.symm⟩)

private theorem sorted_of_pair (key : Key src pins) {first second : aux.V} (diff : first ≠ second)
    (one : outer aux.ball (view.base key) (view.tip key) first)
    (two : outer aux.ball (view.base key) (view.tip key) second)
    (left : view.Allows key false first) (right : view.Allows key true second) :
    view.Sorted key := by
  refine ⟨fun flip => if flip then second else first,?_,?_,?_⟩
  · intro flag back eq
    cases flag <;> cases back <;> first | rfl | exact (diff eq).elim | exact (diff eq.symm).elim
  · rintro (_|_)
    · exact one
    exact two
  rintro (_|_)
  · exact left
  exact right

include large in
theorem sorted_tip (safe : view.chart.Safe) (honest : view.Honest) (key : Key src pins)
    (big : ¬ (source src pins key).2 < 2) : view.Sorted key := by
  let side := decide ((source src pins key).2 = 3)
  have face : (source src pins key).2 = highSlot side := Chart.large big
  have tipEq : view.tip key = step.layer.r.d (view.chart.wall (source src pins key).1 side) := by
    rw [tip,face,view.chart.high]
  have mem : view.base key ∈ step.layer.r.base (view.chart.wall (source src pins key).1 side) :=
    view.place.wall_end _ _ _
  obtain ⟨_,_,_,_,idx,idx',first,second,_,_,distinct,priv,priv',diff,edge,edge',both⟩ :=
    step.layer.tip_port_sides step.full step.done mem
  rw [← tipEq] at both
  have one := (both first).mpr (.inl rfl)
  have two := (both second).mpr (.inr rfl)
  have allow := view.tip_allows large safe honest key face priv edge
  have allow' := view.tip_allows large safe honest key face priv' edge'
  by_cases eq : view.chart.site (source src pins key).1 = idx
  · exact view.sorted_of_pair key diff.symm two one
      (allow' false (.inr fun he => distinct (eq.symm.trans he))) (allow true (.inl rfl))
  exact view.sorted_of_pair key diff one two (allow false (.inr eq)) (allow' true (.inl rfl))

end CFMP7.Flow.ShellRoute.Display
