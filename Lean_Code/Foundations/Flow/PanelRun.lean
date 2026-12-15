import Lean_Code.Foundations.Flow.RiseDisplay

noncomputable section
namespace CFMP7.Flow.ShellRoute
open Ball Combinatorics Combinatorics.StepTower DoubleStep Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {src prev aux : Stage Q}
  {step : Stage.Rise prev aux}

namespace Display
variable {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan}
  (view : Display src step pins) (large : ∀ edge, 7 ≤ target Q edge)

private theorem hit_positive {tip : src.V} {port : plan.Port} (hit : plan.hits tip port) :
    0 < fraction (plan.row port.1) port.2 :=
  lt_of_le_of_ne (fraction_nonneg _ _) fun zero => hit.2 (mul_eq_zero_of_right _ zero.symm)

include large in
private theorem landing_eq {tip : src.V} {one two : plan.Port}
    (hit : plan.hits tip one) (also : plan.hits tip two) :
    view.chart.landing one.1 one.2 = view.chart.landing two.1 two.2 := by
  apply (view.place.read_eq large).mp
  rw [← view.lands,← view.lands]
  exact hit.1.trans also.1.symm

include view large in
theorem crossed : pins.Crossed := by
  intro tip one two hit also diff
  obtain ⟨ne,_,_,_,_,wall⟩ := view.chart.collision (hit_positive hit) (hit_positive also)
    (view.landing_eq large hit also) diff
  exact view.place.crosses large ne wall

include large in
theorem binary (safe : view.chart.Safe) : plan.Binary := by
  intro tip one two hit also diff
  have pos := hit_positive hit
  have paid := hit_positive also
  have same := view.landing_eq large hit also
  obtain ⟨ne,left,right,firstSlot,secondSlot,wall⟩ := view.chart.collision pos paid same diff
  refine ⟨?_,fun test third => safe.at_most pos paid (hit_positive third) same
    (view.landing_eq large hit third) diff⟩
  rw [firstSlot] at pos
  rw [secondSlot] at paid
  have fit := safe.matchCost _ _ left right ne wall pos paid
  unfold bid at fit
  rw [← firstSlot,← secondSlot] at fit
  exact fit

end Display

namespace PanelRun

def endpoints {V : Type} (ball : Ball.Complex V) (axis : Tet V) (split : Split V)
    (idx : Fin (Fintype.card ↥(live ball axis split))) : Bool → V :=
  endAt (DoubleStep.ends axis split ((number (live ball axis split)).symm idx).val)

variable {axis : Tet src.V} {split : Split src.V} {pick : Map4 src.V} {flags : Slot → Bool}
  {pins : Pins (revised src.ball axis split pick flags)}

theorem aligned (core : Core src.ball axis split) (ordered : pins.atEnd = endpoints src.ball axis split) :
    pins.Aligned src.ball axis := by
  have edge (label : Slot) : DoubleStep.Adj src.ball (DoubleStep.ends axis split label).1
      (DoubleStep.ends axis split label).2 := by
    rcases label with arm | (arm | idx)
    · exact core.first.edge arm
    · exact core.second.edge arm
    exact core.frame.cross (pair idx).1 (pair idx).2
  have leg (label : Slot) : Pins.Leg src.ball pins.atEnd (DoubleStep.ends axis split label).1
      (DoubleStep.ends axis split label).2 (DoubleStep.read (live src.ball axis split) label) := by
    by_cases mem : label ∈ live src.ball axis split
    · rw [DoubleStep.read,dif_pos mem,Pins.Leg,ordered]
      refine ⟨false,?_⟩
      simp [endpoints,endAt]
    rw [DoubleStep.read,dif_neg mem,Pins.Leg]
    exact Classical.byContradiction fun notRim => mem (live_iff.mpr
      ⟨(edge label).1,(edge label).2,notRim⟩)
  rintro (idx | (idx | idx)) _
  · rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    exact .cons (leg (.inl (idx,0))) (.one (leg (.inl (idx,1))))
  · rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    exact .cons (leg (.inr (.inl (idx,0)))) (.one (leg (.inr (.inl (idx,1)))))
  rw [List.ofFn_succ,List.ofFn_zero]
  have waistLeg := leg (.inr (.inr idx))
  rw [waist_eq] at waistLeg
  exact .one waistLeg

theorem physical (core : Core src.ball axis split) (ordered : pins.atEnd = endpoints src.ball axis split)
    (view : Display src step pins) (large : ∀ edge, 7 ≤ target Q edge) : pins.Physical src.ball axis := by
  refine ⟨aligned core ordered,view.place.inside,?_,?_,view.crossed large⟩
  · intro idx slot
    rw [view.lands]
    exact (view.place.read_ok large idx slot).2.1
  intro idx
  change 0 < ((schedule src.ball axis split pick).bill idx).2
  rw [bill]
  generalize ((number (live src.ball axis split)).symm idx).val = label
  rcases label with arm | (arm | num) <;> norm_num [ticket]

variable [DecidableEq src.V]

theorem front (core : Core src.ball axis split) (ordered : pins.atEnd = endpoints src.ball axis split)
    (view : Display src step pins) (safe : view.chart.Safe) (large : ∀ edge, 7 ≤ target Q edge)
    (axisSeen : ∀ idx, axis idx ∈ prev.overlap src) (oldSeen : ∀ point ∈ old split, point ∈ prev.overlap src) :
    OpenFront src.ball axis split (revised src.ball axis split pick flags) := by
  have clear : (revised src.ball axis split pick flags).Avoids axis split := by
    intro idx slot
    rw [view.lands]
    have away := (view.place.read_ok large idx slot).2.2.1
    refine ⟨?_,fun mem => away (oldSeen _ mem)⟩
    rintro ⟨key,eq⟩
    exact away (eq ▸ axisSeen key)
  refine ⟨(physical core ordered view large).paths,?_,clear,view.binary large safe⟩
  intro idx slot mem
  exact (clear idx slot).2 ((sdiff_eq_empty_iff_subset.mp (seed_support src.ball axis split)) mem)

theorem run (core : Core src.ball axis split) (ordered : pins.atEnd = endpoints src.ball axis split)
    (view : Display src step pins) (safe : view.chart.Safe) (large : ∀ edge, 7 ≤ target Q edge)
    (axisSeen : ∀ idx, axis idx ∈ prev.overlap src) (oldSeen : ∀ point ∈ old split, point ∈ prev.overlap src)
    {policy : Pins.Policy src.V} (initial : policy pins) (extend : Pins.Extend src.ball axis split policy) :
    Ball.Run src.ball axis := by
  have start : Running src.ball axis split (Pins.stage src.ball axis policy)
      (first src.ball axis split) (budget flags) :=
    .inr ⟨_,front core ordered view safe large axisSeen oldSeen,
      ⟨pins,physical core ordered view large,initial⟩,revised_bills _ _ _ _ _⟩
  exact run_of_layers (b:=bits flags Sum.inl) (c:=bits flags (Sum.inr ∘ Sum.inl))
    (core.seed src.long) start (Pins.reopens extend).advances

end PanelRun
end CFMP7.Flow.ShellRoute
