import Lean_Code.Foundations.Flow.RiseContract
import Lean_Code.Foundations.Flow.SinglePins

noncomputable section
namespace CFMP7.Flow.ShellRoute
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion DoubleStep Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux src later : Stage Q}
  {step : Stage.Rise prev aux} {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan}
  (large : ∀ axis, 7 ≤ target Q axis)

namespace Placed
variable {chart : Chart step (pins.tariff src.ball)}
  (place : Placed chart (src := src) (pins.keyEnd src.ball))

include place large in
theorem joint (ok : chart.Safe) : SinglePins.Joint src.ball pins (chart.read src) := by
  intro point first second one two diff
  have same := (place.read_eq large).mp (one.1.trans two.1.symm)
  obtain ⟨ne,left,right,fa,fb,wall⟩ := chart.collision (first:=first) (second:=second) one.2 two.2 same diff
  refine ⟨?_,place.crosses large ne wall,fun test three => ?_⟩
  · have firstPos := one.2
    have secondPos := two.2
    rw [fa] at firstPos
    rw [fb] at secondPos
    unfold Pins.Match
    rw [fa,fb]
    exact ok.matchCost _ _ _ _ ne wall firstPos secondPos
  exact ok.at_most (test:=test) one.2 two.2 three.2 same
    ((place.read_eq large).mp (one.1.trans three.1.symm)) diff

end Placed

variable [DecidableEq src.V]

def covered (src prev : Stage Q) [DecidableEq src.V] (avoid : Set src.V) (batch : Batch src.V) :=
  avoid ⊆ prev.overlap src ∧ ∀ point ∈ support batch.mid batch.w, point ∈ prev.overlap src

omit [DecidableEq src.V] in
theorem persist (step : Stage.Rise prev aux) : prev.overlap src ⊆ aux.overlap src := by
  rintro point ⟨old,he⟩
  exact ⟨step.inc old,(step.toLink.liftVertex_inc old).trans he⟩

namespace Display
variable (view : Display src step pins) {avoid : Set src.V}

include large view in
theorem covers (seen : covered src prev avoid batch) (hw : ∀ path, 0 ≤ batch.w path) :
    covered src aux avoid plan.next := by
  refine ⟨seen.1.trans (persist step),?_⟩
  intro point mem
  by_contra missed
  have off (idx slot) : plan.dst idx slot ≠ point := by
    intro he
    rw [view.lands] at he
    apply missed
    rw [← he]
    exact ⟨_,(src.lift_recenter aux (view.place.read_ok large idx slot).1).symm⟩
  have pos : 0 < load plan.next point := (through_pos _ _ (plan.nonneg hw) point).mpr mem
  rw [plan.received] at pos
  simp only [if_neg (off _ _),sum_const_zero,mul_zero,add_zero] at pos
  exact missed (persist step (seen.2 point ((through_pos _ _ hw point).mp pos)))

variable (next : Stage.Rise aux later) (turn : Key src pins → Bool)

def following (large : ∀ axis, 7 ≤ target Q axis) (next : Stage.Rise aux later)
    (turn : Key src pins → Bool) (turns : Pins.Turns batch) :
    Display src next (pins.child src.ball turns ((view.rechart large next turn).read src)) where
  chart := view.rechart large next turn
  place := view.replace large next turn
  lands _ _ := rfl

theorem schedule (seen : covered src prev avoid batch) (hw : ∀ path, 0 ≤ batch.w path)
    (ok : (view.rechart large next turn).Safe) :
    let choices := (view.rechart large next turn).read src
    SinglePins.Via src.ball pins choices ∧
      (∀ key slot, choices key slot ∉ avoid ∧ choices key slot ∉ support plan.next.mid plan.next.w) ∧
      SinglePins.Joint src.ball pins choices ∧
      ∀ turns, ∃ result : Display src next (pins.child src.ball turns choices),
        result.chart.Safe ∧ (∀ key, Wave.regular ((pins.after src.ball turns choices).row key)) ∧
        covered src aux avoid plan.next := by
  have mapped := view.covers large seen hw
  let located := view.replace large next turn
  refine ⟨fun key slot => (located.read_ok large key slot).2.1,fun key slot => ?_,
    located.joint large ok,fun turns => ⟨view.following large next turn turns,ok,?_,mapped⟩⟩
  · have away := (located.read_ok large key slot).2.2.1
    exact ⟨fun mem => away (mapped.1 mem),fun mem => away (mapped.2 _ mem)⟩
  intro key
  change Wave.regular (pins.tariff src.ball key)
  rcases pins.newTariff src.ball key with ⟨_,_,he⟩|he|he <;> rw [he] <;> trivial

end Display
end CFMP7.Flow.ShellRoute
