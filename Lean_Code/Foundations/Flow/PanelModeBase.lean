import Lean_Code.Foundations.Flow.RiseMode

noncomputable section
namespace CFMP7.Flow.ShellRoute.Display
open Ball Combinatorics Combinatorics.StepTower DoubleStep
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux src : Stage Q}
  {step : Stage.Rise prev aux} {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan}
  (view : Display src step pins) (large : ∀ axis, 7 ≤ target Q axis)

def WaistPartner (key : Fin plan.n) (flip rev : Bool) : Prop :=
  ∃ other side back, key ≠ other ∧ plan.row other = .waist ∧
    view.chart.wall key flip = view.chart.wall other side ∧ pins.atEnd key rev = pins.atEnd other back

theorem nonwaist_fraction {row : Row} (active : row ≠ .waist) (flip : Bool) :
    0 < fraction row (highSlot flip) := by
  apply mul_pos (rate_bounds row).1
  apply inv_pos.mpr
  cases row with
  | waist => contradiction
  | two left right =>
    cases flip
    · exact lt_of_lt_of_le (by norm_num) (D_pos left).2.1
    exact lt_of_lt_of_le (by norm_num) (D_pos right).2.1
  | _ =>
    have high : ¬highSlot flip < 2 := by cases flip <;> decide
    generalize highSlot flip = slot at high ⊢
    fin_cases slot <;> first | contradiction | norm_num [cost,Flow.D,ratio]

private theorem free_face {row : Row} (active : row ≠ .waist) (flip rev : Bool) (hint : Option Bool) :
    freeTip row (highSlot flip) hint = some rev ↔
      row = .nearPrivate ∧ flip = false ∧ hint.getD false = rev := by
  cases row <;> cases flip <;> simp_all [freeTip,highSlot]

include large in
theorem alone_of_waist (safe : view.chart.Safe) {key other : Fin plan.n} {flip side : Bool}
    (active : plan.row key ≠ .waist) (zero : plan.row other = .waist)
    (wall : view.chart.wall key flip = view.chart.wall other side)
    (test : plan.Port) (paid : plan.hits (plan.lands (key,highSlot flip)) test) :
    test = (key,highSlot flip) := by
  by_contra diff
  have same : view.chart.landing key (highSlot flip) = view.chart.landing test.1 test.2 := by
    apply (view.place.read_eq large).mp
    rw [← view.lands,← view.lands]
    exact paid.1.symm
  have positive : 0 < fraction (plan.row test.1) test.2 := by
    refine lt_of_le_of_ne (fraction_nonneg _ _) fun eq => paid.2 ?_
    exact mul_eq_zero_of_right _ eq.symm
  obtain ⟨ne,left,right,slot,pos,also⟩ := view.chart.collision (first := (key,highSlot flip))
    (second := test) (nonwaist_fraction active flip) positive same (Ne.symm diff)
  have align : flip = left := by
    change highSlot flip = highSlot left at slot
    cases flip <;> cases left <;> first | rfl | contradiction
  subst left
  have eq := (safe.pair key test.1 other flip right side ne also wall).resolve_left
    (fun eq => active (eq ▸ zero))
  rw [← eq,zero,pos] at positive
  cases right <;> simp [highSlot,fraction,cost] at positive

include large in
theorem honest_panel (safe : view.chart.Safe) (loaded : ∀ idx, 0 < (plan.bill idx).2)
    (waist : ∀ key, plan.row key = .waist → ∀ flip rev,
      pins.hint key (highSlot flip) = some rev ↔ view.Partner key flip rev)
    (near : ∀ key, plan.row key ≠ .waist → ∀ flip rev,
      plan.row key = .nearPrivate ∧ flip = false ∧ (pins.hint key (highSlot flip)).getD false = rev ↔
        view.WaistPartner key flip rev) : view.Honest := by
  have paid (idx : Fin plan.n) (active : plan.row idx ≠ .waist) (flip : Bool) :
      value (plan.inlet (idx,highSlot flip)) ≠ 0 :=
    (mul_pos (loaded idx) (nonwaist_fraction active flip)).ne'
  intro key flip rev
  by_cases zero : plan.row key = .waist
  · rw [Pins.adjacent,zero]
    exact waist key zero flip rev
  have hit : plan.hits (plan.lands (key,highSlot flip)) (key,highSlot flip) := ⟨rfl,paid key zero flip⟩
  have fallback := (free_face zero flip rev (pins.hint key (highSlot flip))).trans (near key zero flip rev)
  rw [adjacent_of_paid hit]
  constructor
  · intro mode
    rw [Pins.mode] at mode
    split at mode
    · rename_i met
      exact view.partner_of_meets large hit ((Option.some.inj mode) ▸ met)
    split at mode
    · rename_i met
      exact view.partner_of_meets large hit ((Option.some.inj mode) ▸ met)
    obtain ⟨other,side,back,ne,_,wall,common⟩ := fallback.mp mode
    exact ⟨other,side,back,ne,wall,common⟩
  rintro ⟨other,side,back,ne,wall,common⟩
  by_cases unpaid : plan.row other = .waist
  · rw [Pins.free_mode hit (view.alone_of_waist large safe zero unpaid wall)]
    exact fallback.mpr ⟨other,side,back,ne,unpaid,wall,common⟩
  have also : plan.hits (plan.lands (key,highSlot flip)) (other,highSlot side) := by
    refine ⟨?_,paid other unpaid side⟩
    change plan.dst other (highSlot side) = plan.dst key (highSlot flip)
    rw [view.lands,view.lands,view.place.read_eq large,view.chart.high,view.chart.high,wall]
  have diff : (key,highSlot flip) ≠ (other,highSlot side) := fun eq => ne (congrArg Prod.fst eq)
  exact (view.shared_end large safe hit also diff (rev := rev) (back := back) common).2

end CFMP7.Flow.ShellRoute.Display
