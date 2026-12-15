import Lean_Code.Foundations.Flow.DoubleNextPaths

noncomputable section
namespace CFMP7.Flow.DoubleStep.Pins
open Ball Finset Schedule.Successors
open scoped Classical

variable {V : Type} [Fintype V] {batch : Batch V} {plan : Schedule batch} {pins : Pins plan}
  {ball : Ball.Complex V} {axis : Tet V} {split : Split V} {turns : Turns batch}

abbrev Choices (pins : Pins plan) (ball : Ball.Complex V) := Fin (pins.size ball) → Fin 4 → V
abbrev Outlet (pins : Pins plan) (ball : Ball.Complex V) := Fin (pins.size ball) × Fin 4

def Sends (pins : Pins plan) (ball : Ball.Complex V) (choices : pins.Choices ball)
    (tip : V) (port : pins.Outlet ball) :=
  choices port.1 port.2 = tip ∧ 0 < fraction (pins.tariff ball port.1) port.2

def Match (pins : Pins plan) (ball : Ball.Complex V) (first second : pins.Outlet ball) :=
  ∃ side, Flow.D (ratio side) ≤ cost (pins.tariff ball first.1) first.2 ∧
    Flow.D (ratio side)⁻¹ ≤ cost (pins.tariff ball second.1) second.2

structure Options [DecidableEq V] (pins : Pins plan) (ball : Ball.Complex V) (axis : Tet V)
    (split : Split V) (choices : pins.Choices ball) : Prop where
  via : ∀ idx slot, face ball (pins.point ball idx).1 (pins.point ball idx).2 (choices idx slot)
  off : ∀ idx slot, choices idx slot ∉ Set.range axis ∧ choices idx slot ∉ old split ∧
    choices idx slot ∉ support plan.next.mid plan.next.w
  joint : ∀ tip first second, pins.Sends ball choices tip first → pins.Sends ball choices tip second →
    first ≠ second → (pins.Match ball first second ∨ pins.Match ball second first) ∧
      (∃ dir back, pins.keyEnd ball first.1 dir = pins.keyEnd ball second.1 back ∧
        pins.keyEnd ball first.1 (!dir) ≠ pins.keyEnd ball second.1 (!back)) ∧
      ∀ test, pins.Sends ball choices tip test → test = first ∨ test = second

def after (pins : Pins plan) (ball : Ball.Complex V) (turns : Turns batch) (choices : pins.Choices ball) :=
  (pins.branch ball turns).next (pins.tariff ball) choices

def child (pins : Pins plan) (ball : Ball.Complex V) (turns : Turns batch) (choices : pins.Choices ball) :
    Pins (pins.after ball turns choices) where
  atEnd := pins.keyEnd ball
  distinct := fun idx => (pins.specification ball idx).1.1
  hint := fun _ _ => none

variable {choices : pins.Choices ball}

theorem Physical.nextLoaded (physical : pins.Physical ball axis) (turns : Turns batch)
    (choices : pins.Choices ball) (idx : Fin (pins.size ball)) :
    0 < ((pins.after ball turns choices).bill idx).2 := by
  change 0 < edgeMass plan.next.mid plan.next.w (pins.branch ball turns).read idx
  rw [(pins.separate ball turns).received]
  obtain ⟨port,used⟩ := (pins.specification ball idx).2
  have donors_iff (test) : test ∈ (pins.branch ball turns).donors idx ↔
      pins.Feeds (pins.point ball idx).1 (pins.point ball idx).2 test := by
    rw [donors,mem_filter,and_iff_right (mem_univ _)]
    exact pins.funds_iff ball turns idx test
  refine sum_pos ?_ ⟨port,(donors_iff _).mpr used⟩
  intro test mem
  exact lt_of_le_of_ne (mul_nonneg (physical.loaded test.1).le (fraction_nonneg _ _))
    ((donors_iff _).mp mem).1.2.symm

theorem sends {tip : V} {port : pins.Outlet ball}
    (hit : (pins.after ball turns choices).hits tip port) : pins.Sends ball choices tip port := by
  refine ⟨hit.1,lt_of_le_of_ne (fraction_nonneg _ _) ?_⟩
  intro zero
  apply hit.2
  exact mul_eq_zero_of_right _ zero.symm

theorem Arranged.aligned (arr : pins.Arranged ball axis turns) (nonneg : ∀ path, 0 ≤ batch.w path)
    (choices : pins.Choices ball) : (pins.child ball turns choices).Aligned ball axis := by
  intro path pos
  obtain ⟨src,good⟩ := positive_child plan nonneg path pos
  change Tour ball (pins.keyEnd ball) (Ball.ends axis (batch.tag path.1)).1
    (Ball.ends axis (batch.tag path.1)).2 (plan.next.mid path) (List.ofFn ((pins.branch ball turns).read path))
  rw [read_order]
  exact (arr path.1 src).travel path.2 good

variable [DecidableEq V]

theorem Options.binary (opt : pins.Options ball axis split choices) (turns : Turns batch) :
    (pins.after ball turns choices).Binary := by
  intro tip first second hit also diff
  obtain ⟨fit,_,only⟩ := opt.joint tip first second (sends hit) (sends also) diff
  exact ⟨fit,fun test pay => only _ (sends pay)⟩

theorem Options.physical (opt : pins.Options ball axis split choices) (physical : pins.Physical ball axis)
    (arr : pins.Arranged ball axis turns) (nonneg : ∀ path, 0 ≤ batch.w path) :
    (pins.child ball turns choices).Physical ball axis := by
  refine ⟨arr.aligned nonneg _,fun idx => (pins.specification ball idx).1,opt.via,
    physical.nextLoaded turns choices,?_⟩
  intro tip first second hit also diff
  exact (opt.joint tip first second (sends hit) (sends also) diff).2.1

theorem Options.jump (opt : pins.Options ball axis split choices) (physical : pins.Physical ball axis)
    (arr : pins.Arranged ball axis turns) (nonneg : ∀ path, 0 ≤ batch.w path)
    (front : OpenFront ball axis split plan) :
    ∃ jump : Jump ball axis split plan, jump.next = pins.after ball turns choices ∧
      jump.pay = (ledger physical.crossed front.binary).pay := by
  let book := ledger physical.crossed front.binary
  obtain ⟨index,inject,paid⟩ := pins.slots ball turns book nonneg front.fresh
  refine ⟨⟨_,pins.branch ball turns,pins.tariff ball,choices,book.pay,index,inject,
    pins.separate ball turns,paid,?_,?_,?_,opt.binary turns⟩,rfl,rfl⟩
  · exact fun path pos => (arr path pos).ready (fun idx => (pins.specification ball idx).1) opt.via
  · intro idx slot
    obtain ⟨off,clear,fresh⟩ := opt.off idx slot
    refine ⟨off,clear,fun mem => fresh ((through_pos _ _ (plan.nonneg nonneg) _).mp ?_)⟩
    change 0 < load plan.next _
    rw [front.fresh.unchanged mem]
    exact (through_pos _ _ nonneg _).mpr mem
  intro idx slot edge pos weight eq
  have hit : plan.hits (plan.dst edge pos) (edge,pos) := ⟨rfl,(mul_pos (physical.loaded edge) weight).ne'⟩
  apply (opt.off idx slot).2.2
  rw [eq]
  exact (mem_sdiff.mp (book.added nonneg front.fresh hit)).1

abbrev Policy (V : Type) := ∀ {batch : Batch V} {plan : Schedule batch}, Pins plan → Prop

def stage (ball : Ball.Complex V) (axis : Tet V) (policy : Policy V) : Invariant V :=
  fun _ plan => ∃ pins : Pins plan, pins.Physical ball axis ∧ policy pins

def Extend (ball : Ball.Complex V) (axis : Tet V) (split : Split V) (policy : Policy V) :=
  ∀ {batch : Batch V} {plan : Schedule batch} (pins : Pins plan), pins.Physical ball axis →
    Process ball axis split batch → OpenFront ball axis split plan → policy pins →
    ¬ Frozen ball axis batch → ¬ Frozen ball axis plan.next →
    ∃ choices : pins.Choices ball, pins.Options ball axis split choices ∧
      ∀ turns, pins.Arranged ball axis turns → policy (pins.child ball turns choices)

theorem reopens {policy : Policy V} (step : Extend ball axis split policy) :
    Reopens ball axis split (stage ball axis policy) := by
  rintro batch plan proc front ⟨pins,physical,current⟩ openNow openNext
  obtain ⟨choices,opt,later⟩ := step pins physical proc front current openNow openNext
  obtain ⟨turns,arr⟩ := physical.arrange
  obtain ⟨jump,eq,_⟩ := opt.jump physical arr proc.nonneg front
  refine ⟨jump,?_⟩
  rw [eq]
  exact ⟨_,opt.physical physical arr proc.nonneg,later turns arr⟩

end CFMP7.Flow.DoubleStep.Pins
