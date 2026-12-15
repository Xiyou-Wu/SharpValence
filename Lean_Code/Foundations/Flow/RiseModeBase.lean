import Lean_Code.Foundations.Flow.RiseDisplay

noncomputable section
namespace CFMP7.Flow.ShellRoute.Display
open Ball Combinatorics Combinatorics.StepTower DoubleStep
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux src : Stage Q}
  {step : Stage.Rise prev aux} {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan}
  (view : Display src step pins) (large : ∀ axis, 7 ≤ target Q axis)

def Partner (key : Fin plan.n) (flip dir : Bool) : Prop :=
  ∃ other side back, key ≠ other ∧ view.chart.wall key flip = view.chart.wall other side ∧
    pins.atEnd key dir = pins.atEnd other back

def Honest : Prop := ∀ key flip dir,
  pins.adjacent key (highSlot flip) = some dir ↔ view.Partner key flip dir

include large in
theorem partner_iff_vertex (key : Fin plan.n) (flip dir : Bool) :
    view.Partner key flip dir ↔ ∃ other side back, key ≠ other ∧
      view.chart.wall key flip = view.chart.wall other side ∧
      view.place.vertex key dir = view.place.vertex other back := by
  constructor
  · rintro ⟨other,side,back,ne,wall,eq⟩
    refine ⟨other,side,back,ne,wall,prev.liftVertex_injective large ?_⟩
    rw [← view.place.carried,← view.place.carried,eq]
  rintro ⟨other,side,back,ne,wall,eq⟩
  refine ⟨other,side,back,ne,wall,src.liftVertex_injective large ?_⟩
  rw [view.place.carried,view.place.carried,eq]

variable {tip : src.V} {first second : plan.Port} {rev back : Bool}

private theorem paid_fraction (hit : plan.hits tip first) :
    0 < fraction (plan.row first.1) first.2 := by
  refine lt_of_le_of_ne (fraction_nonneg _ _) fun zero => hit.2 ?_
  exact mul_eq_zero_of_right _ zero.symm

include large in
private theorem paid_landing (one : plan.hits tip first) (two : plan.hits tip second) :
    view.chart.landing first.1 first.2 = view.chart.landing second.1 second.2 := by
  apply (view.place.read_eq large).mp
  rw [← view.lands,← view.lands]
  exact one.1.trans two.1.symm

include large in
theorem partner_of_meets {key : Fin plan.n} {flip : Bool} (hit : plan.hits tip (key,highSlot flip))
    (met : pins.Meets (key,highSlot flip) rev) : view.Partner key flip rev := by
  obtain ⟨other,diff,also,back,eq⟩ := met
  rw [hit.1] at also
  obtain ⟨ne,left,right,slot,_,wall⟩ := view.chart.collision (paid_fraction hit) (paid_fraction also)
    (view.paid_landing large hit also) diff.symm
  have align : flip = left := by
    change highSlot flip = highSlot left at slot
    cases flip <;> cases left <;> first | rfl | contradiction
  exact ⟨other.1,right,back,ne,align.symm ▸ wall,eq.symm⟩

include large in
theorem shared_end (safe : view.chart.Safe) (one : plan.hits tip first) (two : plan.hits tip second)
    (diff : first ≠ second) (common : pins.root first rev = pins.root second back) :
    ¬ first.2 < 2 ∧ pins.mode first = some rev := by
  have same := view.paid_landing large one two
  obtain ⟨ne,left,right,slot,_,wall⟩ := view.chart.collision (paid_fraction one) (paid_fraction two) same diff
  have only (test : plan.Port) (hit : plan.hits tip test) : test = first ∨ test = second :=
    safe.at_most (paid_fraction one) (paid_fraction two) (paid_fraction hit) same
      (view.paid_landing large one hit) diff
  obtain ⟨dir,other,meet,apart⟩ := view.place.crosses large ne wall
  have aligned : rev = dir := by
    by_contra wrong
    have flip : rev = !dir := by revert wrong; cases rev <;> cases dir <;> decide
    rw [flip] at common
    exact diff.symm (Pins.exclusive (pins := pins) (rev := dir) (back := other) only meet apart
      second ⟨two,back,common.symm⟩)
  rw [aligned]
  refine ⟨?_,Pins.shared_mode (pins := pins) (back := other) one two diff only meet apart⟩
  rw [slot]
  cases left <;> decide

include large in
theorem tariff_eq_quote (safe : view.chart.Safe) (key : Key src pins) {port : plan.Port}
    (feed : pins.Feeds (pins.point src.ball key).1 (pins.point src.ball key).2 port)
    (root : pins.root port rev = (pins.point src.ball key).1) :
    pins.tariff src.ball key = pins.quote port rev := by
  obtain ⟨hit,start,tariff⟩ := source_data key
  have common : pins.root (source src pins key) (dir src pins key) = pins.root port rev :=
    start.trans root.symm
  rw [tariff]
  by_cases eq : source src pins key = port
  · rw [eq] at common ⊢
    rw [Pins.same_dir common]
  obtain ⟨high,mode⟩ := view.shared_end large safe hit feed.1 eq common
  obtain ⟨high',mode'⟩ := view.shared_end large safe feed.1 hit (Ne.symm eq) common.symm
  rw [Pins.quote,Pins.quote,if_neg high,if_neg high',if_pos mode,if_pos mode']

theorem adjacent_of_paid {key : Fin plan.n} {flip : Bool} (hit : plan.hits tip (key,highSlot flip)) :
    pins.adjacent key (highSlot flip) = pins.mode (key,highSlot flip) := by
  have paid : 0 < fraction (plan.row key) (highSlot flip) := paid_fraction hit
  rw [Pins.adjacent]
  cases row : plan.row key <;> try rfl
  rw [row] at paid
  cases flip <;> simp [highSlot,fraction,cost] at paid

variable {view}

theorem Honest.adjacent_none_iff (honest : view.Honest) (key : Fin plan.n) (flip : Bool) :
    pins.adjacent key (highSlot flip) = none ↔ ∀ dir, ¬ view.Partner key flip dir := by
  simp only [← honest key flip]
  cases pins.adjacent key (highSlot flip) <;> simp

include large in
theorem Honest.tariff_face (honest : view.Honest) (safe : view.chart.Safe) (key : Key src pins)
    {port : plan.Port} {flip : Bool}
    (feed : pins.Feeds (pins.point src.ball key).1 (pins.point src.ball key).2 port)
    (root : pins.root port rev = (pins.point src.ball key).1) (face : port.2 = highSlot flip) :
    pins.tariff src.ball key = if view.Partner port.1 flip rev then .merge else .single := by
  rw [view.tariff_eq_quote large safe key feed root]
  have high : ¬ port.2 < 2 := by rw [face]; cases flip <;> decide
  have eq : pins.adjacent port.1 (highSlot flip) = pins.mode port := by
    have hit : plan.hits (pins.point src.ball key).2 (port.1,highSlot flip) := by
      rw [← face]; exact feed.1
    rw [adjacent_of_paid hit,← face]
  rw [Pins.quote,if_neg high,← eq]
  by_cases peer : view.Partner port.1 flip rev <;> simp [honest port.1 flip rev,peer]

include large in
theorem Honest.tariff_face_iff (honest : view.Honest) (safe : view.chart.Safe) (key : Key src pins)
    {port : plan.Port} {flip : Bool}
    (feed : pins.Feeds (pins.point src.ball key).1 (pins.point src.ball key).2 port)
    (root : pins.root port rev = (pins.point src.ball key).1) (face : port.2 = highSlot flip) :
    (pins.tariff src.ball key = .merge ↔ view.Partner port.1 flip rev) ∧
    (pins.tariff src.ball key = .single ↔ ¬ view.Partner port.1 flip rev) := by
  rw [honest.tariff_face large safe key feed root face]
  by_cases peer : view.Partner port.1 flip rev <;> simp [peer]

end CFMP7.Flow.ShellRoute.Display
