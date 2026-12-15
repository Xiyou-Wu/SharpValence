import Lean_Code.Foundations.Flow.RiseDisplay
import Lean_Code.Foundations.Flow.RisePrivatePort

noncomputable section
namespace CFMP7.Flow.ShellRoute
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion DoubleStep
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux src : Stage Q}
  {step : Stage.Rise prev aux} {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan}

theorem source_positive (key : Key src pins) :
    0 < fraction (plan.row (source src pins key).1) (source src pins key).2 := by
  refine lt_of_le_of_ne (fraction_nonneg _ _) ?_
  intro zero
  exact (source_data key).1.2 (mul_eq_zero_of_right _ zero.symm)

private theorem sole_slot {row : Row} {slot : Fin 4} (three : sectors row = 3)
    (small : slot < 2) (pos : 0 < fraction row slot) : slot = 0 := by
  by_contra ne
  have one : slot = 1 := by omega
  rw [one] at pos
  exact (by decide : (3 : ℕ) ≠ 2) (three.symm.trans (Chart.priced_one pos))

theorem jointAt_two {row : Row} {slot : Fin 4} (two : sectors row = 2) (small : slot < 2)
    (left right : Option Bool) : jointAt row slot left right =
      if row = .nearFrozen ∧ slot = 1 then .j2solo
      else .j2 (attach (if decide (slot = 1) ^^ reversed row then right else left)) := by
  rcases (show slot = 0 ∨ slot = 1 by omega) with rfl|rfl <;>
    cases row <;> first | contradiction | simp [jointAt,reversed]

theorem jointAt_three {row : Row} (three : sectors row = 3) (slot : Fin 4)
    (left right : Option Bool) : jointAt row slot left right =
      if row = .single then .j3single (attach right) else .j3 (attach left) (attach right) := by
  cases row <;> simp [sectors,jointAt] at three ⊢

namespace Display
variable (view : Display src step pins) (key : Key src pins) (small : (source src pins key).2 < 2)

theorem tip_mem_iff (other : Key src pins) :
    view.tip other ∈ step.layer.L (view.chart.site (source src pins key).1) ↔
      (source src pins other).1 = (source src pins key).1 ∧ (source src pins other).2 < 2 :=
  view.chart.landing_mem_iff _ _ _

def neighbor (flip : Bool) : aux.V :=
  let port := source src pins key
  let row := plan.row port.1
  if flip = decide (sectors row = 2) then
    view.chart.landing port.1 (highSlot (decide (port.2 = 1) ^^ reversed row))
  else (view.chart.private_pair port.1 small).choose

theorem neighbor_pair :
    view.neighbor key small false ≠ view.neighbor key small true ∧
    ∀ point, outer aux.ball (view.base key) (view.tip key) point ↔
      point = view.neighbor key small false ∨ point = view.neighbor key small true := by
  let port := source src pins key
  have ends : view.base key = step.layer.a (view.chart.site port.1) ∨
      view.base key = step.layer.b (view.chart.site port.1) := by
    rw [step.left,step.right]
    exact (view.place.vertex_mem port.1 (dir src pins key)).imp (congrArg step.inc) (congrArg step.inc)
  obtain ⟨diff,_,pair⟩ := (view.chart.private_pair port.1 small).choose_spec
  have sides (point : aux.V) := (step.layer.private_port_iff step.full step.done
    (view.chart.own port.1 small) ends (other := point)).trans (pair point)
  by_cases two : sectors (plan.row (source src pins key).1) = 2
  · simp only [neighbor,decide_eq_true two,Bool.false_eq_true,↓reduceIte]
    exact ⟨diff,sides⟩
  simp only [neighbor,decide_eq_false two,Bool.true_eq_false,↓reduceIte]
  exact ⟨diff.symm,fun point => (sides point).trans or_comm⟩

theorem neighbor_injective : Function.Injective (view.neighbor key small) := by
  have diff := (view.neighbor_pair key small).1
  intro first second eq
  cases first <;> cases second <;> first | rfl | exact (diff eq).elim | exact (diff eq.symm).elim

theorem outer_iff_neighbor (point : aux.V) :
    outer aux.ball (view.base key) (view.tip key) point ↔ ∃ flip, view.neighbor key small flip = point := by
  rw [(view.neighbor_pair key small).2]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨false,rfl⟩
    exact ⟨true,rfl⟩
  rintro ⟨(_|_),rfl⟩
  · exact .inl rfl
  exact .inr rfl

theorem neighbor_outer (flip : Bool) :
    outer aux.ball (view.base key) (view.tip key) (view.neighbor key small flip) :=
  (view.outer_iff_neighbor key small _).mpr ⟨flip,rfl⟩

theorem neighbor_new (flip : Bool) : view.neighbor key small flip ∉ Set.range step.inc := by
  obtain ⟨_,_,adj⟩ := step.layer.outer_port step.full step.done (step.old.mpr (view.old key))
    (view.neighbor_outer key small flip)
  exact fun old => step.layer.port_new adj.right (step.old.mpr old)

theorem private_two (two : sectors (plan.row (source src pins key).1) = 2) :
    let port := source src pins key
    view.neighbor key small false ∈ step.layer.L (view.chart.site port.1) ∧
    view.neighbor key small true = view.chart.landing port.1
      (highSlot (decide (port.2 = 1) ^^ reversed (plan.row port.1))) := by
  simp only [neighbor,decide_eq_true two,Bool.false_eq_true,↓reduceIte,and_true]
  exact (view.chart.private_pair _ small).choose_spec.2.1.resolve_right (fun hit => hit.1 two)

include small in
private theorem three_flag (three : sectors (plan.row (source src pins key).1) = 3) :
    (decide ((source src pins key).2 = 1) ^^ reversed (plan.row (source src pins key).1)) = false := by
  have zero := sole_slot three small (source_positive key)
  rw [zero]
  cases eq : plan.row (source src pins key).1 <;> rw [eq] at three <;> first | rfl | contradiction

theorem private_three_left (three : sectors (plan.row (source src pins key).1) = 3) :
    view.neighbor key small false = view.chart.landing (source src pins key).1 (highSlot false) := by
  have notTwo : sectors (plan.row (source src pins key).1) ≠ 2 := by rw [three]; decide
  unfold neighbor
  exact (if_pos (decide_eq_false notTwo).symm).trans (congrArg (fun side =>
    view.chart.landing (source src pins key).1 (highSlot side)) (three_flag key small three))

theorem private_three (three : sectors (plan.row (source src pins key).1) = 3) (flip : Bool) :
    let port := source src pins key
    view.neighbor key small flip = view.chart.landing port.1 (highSlot flip) ∨
      view.neighbor key small flip ∈ step.layer.L (view.chart.site port.1) ∧
        ∀ other : plan.Port, 0 < fraction (plan.row other.1) other.2 →
          view.chart.landing other.1 other.2 ≠ view.neighbor key small flip := by
  intro port
  have order : view.neighbor key small flip = view.chart.landing port.1 (highSlot flip) ∨
      view.neighbor key small flip ∈ step.layer.L (view.chart.site port.1) := by
    cases flip
    · exact .inl (view.private_three_left key small three)
    have notTwo : sectors (plan.row (source src pins key).1) ≠ 2 := by rw [three]; decide
    have casesNext := (view.chart.private_pair port.1 small).choose_spec.2.1
    simp only [neighbor,decide_eq_false notTwo,Bool.true_eq_false,↓reduceIte]
    exact casesNext.symm.imp_left fun hit => hit.2.trans (congrArg (fun side =>
      view.chart.landing port.1 (highSlot (!side))) (three_flag key small three))
  rcases order with eq|mem
  · exact .inl eq
  refine .inr ⟨mem,?_⟩
  rintro ⟨other,slot⟩ pos eq
  obtain ⟨same,low⟩ := (view.chart.landing_mem_iff port.1 other slot).mp (eq.symm ▸ mem)
  change other = port.1 at same
  subst other
  have sameSlot : slot = port.2 := (sole_slot three low pos).trans
    (sole_slot three small (source_positive key)).symm
  apply (view.neighbor_outer key small flip).1.2.2.1
  exact (congrArg (view.chart.landing port.1) sameSlot.symm).trans eq

theorem private_three_hit (three : sectors (plan.row (source src pins key).1) = 3)
    (flip : Bool) (other : Key src pins) (hit : view.tip other = view.neighbor key small flip) :
    view.tip other = view.chart.landing (source src pins key).1 (highSlot flip) := by
  rcases view.private_three key small three flip with eq|⟨_,avoid⟩
  · exact hit.trans eq
  exact (avoid _ (source_positive other) hit).elim

end Display
end CFMP7.Flow.ShellRoute
