import Lean_Code.Foundations.Flow.DoubleNextSeed

noncomputable section
namespace CFMP7.Flow.DoubleStep
open Ball Finset Combinatorics
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {ball : Ball.Complex V} {axis : Tet V}
    {split : Split V} {pick : Map4 V} {flags : Slot → Bool} {batch : Batch V} {plan : Schedule batch}

def Layout.rebill (layout : Layout ball axis split pick) (long : LongConstruction ball)
    (flags : Slot → Bool) : Rebill (revised ball axis split pick flags) :=
  (Pins.ledger (layout.physical long flags).crossed (layout.revisedBinary long)).pay

def Layout.charged (layout : Layout ball axis split pick) (long : LongConstruction ball)
    (flags : Slot → Bool) : (revised ball axis split pick flags).Charges (budget flags) :=
  (layout.rebill long flags).charge (revised_bills _ _ _ _ _)

theorem Layout.prepared (layout : Layout ball axis split pick) (long : LongConstruction ball)
    (flags : Slot → Bool) :
    let pins := layout.pins flags
    let pay := layout.rebill long flags
    ∃ turns, pins.Arranged ball axis turns ∧
      (∃ pos : Fin (pins.size ball) → Fin pay.out.length, Function.Injective pos ∧
        ∀ idx, (pins.branch ball turns).covers (pins.tariff ball) idx (pay.out.get (pos idx))) ∧
      ∀ choices, (pins.after ball turns choices).bills.Subperm (layout.charged long flags).next := by
  let physical := layout.physical long flags
  let book := Pins.ledger physical.crossed (layout.revisedBinary (flags:=flags) long)
  have nonneg := (show Process ball axis split (first ball axis split) from .init).nonneg
  have fresh := (layout.front long flags).fresh
  obtain ⟨turns,arr⟩ := physical.arrange
  exact ⟨turns,arr,(layout.pins flags).slots ball turns book nonneg fresh,
    (layout.pins flags).paidBills ball turns book nonneg fresh⟩

theorem prepared_start (long : LongConstruction ball) (qualified : Qualified ball)
    {block : Tet V} (belongs : block ∈ ball.blocks) (side : Pair) (inside : Inside ball block side.1)
    (deep : Deep ball (axes block side)) :
    let axis := axes block side
    ∃ split pick, ∃ layout : Layout ball axis split pick,
      let flags := mask ball axis split
      let pins := layout.pins flags
      let plan := revised ball axis split pick flags
      SeedOK ball axis split ∧ pins.Physical ball axis ∧ OpenFront ball axis split plan ∧
      0 < pins.size ball ∧ ¬ Frozen ball axis plan.next ∧
      ∃ turns, pins.Arranged ball axis turns ∧
        ∀ choices, (pins.after ball turns choices).bills.Subperm (layout.charged long flags).next := by
  obtain ⟨split,pick,layout,seed,_⟩ := start long qualified belongs side inside
  let flags := mask ball (axes block side) split
  have physical := layout.physical long flags
  have active := deep.active layout flags
  obtain ⟨turns,arr,_,paid⟩ := layout.prepared long flags
  refine ⟨split,pick,layout,seed,physical,layout.front long flags,active,?_,turns,arr,paid⟩
  have nonneg := (show Process ball (axes block side) split (first ball (axes block side) split) from .init).nonneg
  exact fun frozen => active.ne' ((physical.frozen nonneg).mp frozen)

theorem Layout.run_revised (layout : Layout ball axis split pick) (long : LongConstruction ball)
    {policy : Pins.Policy V} (initial : policy (layout.pins flags)) (step : Pins.Extend ball axis split policy) :
    Ball.Run ball axis := by
  have start : Running ball axis split (Pins.stage ball axis policy) (first ball axis split) (budget flags) :=
    .inr ⟨_,layout.front long flags,⟨_,layout.physical long flags,initial⟩,revised_bills _ _ _ _ _⟩
  exact run_of_layers (b:=bits flags Sum.inl) (c:=bits flags (Sum.inr ∘ Sum.inl))
    (layout.toCore.seed long) start (Pins.reopens step).advances

omit [Fintype V] [DecidableEq V] in
theorem revised_full (ball : Ball.Complex V) (axis : Tet V) (split : Split V) (pick : Map4 V) :
    revised ball axis split pick (fun _ => true) = schedule ball axis split pick := by
  have eq (label : Slot) : (retag (fun _ => true) label).1 = (ticket label).1 := by
    unfold retag
    split
    · rename_i nearRow
      exact nearRow.symm
    rfl
  simp only [revised,eq]
  rfl

theorem Layout.run_full (layout : Layout ball axis split pick) (long : LongConstruction ball)
    {policy : Pins.Policy V} (initial : policy (layout.pins fun _ => true))
    (step : Pins.Extend ball axis split policy) : Ball.Run ball axis := by
  apply layout.run long _ (Pins.reopens step)
  rw [← revised_full]
  exact ⟨_,layout.physical long _,initial⟩

theorem Layout.run_after (layout : Layout ball axis split pick) (long : LongConstruction ball)
    {choices : (layout.pins flags).Choices ball} (opt : (layout.pins flags).Options ball axis split choices)
    {policy : Pins.Policy V} (start : ∀ turns, (layout.pins flags).Arranged ball axis turns →
      policy ((layout.pins flags).child ball turns choices)) (step : Pins.Extend ball axis split policy) :
    Ball.Run ball axis := by
  let later := Running ball axis split (Pins.stage ball axis policy)
  let initial := first ball axis split
  let stages : Batch V → List Flow.Edge → Prop := fun current edges =>
    (current = initial ∧ edges = budget flags) ∨ later current edges
  have base : stages initial (budget flags) := .inl ⟨rfl,rfl⟩
  refine run_of_layers (P:=stages) (b:=bits flags Sum.inl) (c:=bits flags (Sum.inr ∘ Sum.inl))
    (layout.toCore.seed long) base ?_
  rintro current edges proc (⟨rfl,rfl⟩|next) notFrozen
  · have front := layout.front long flags
    have physical := layout.physical long flags
    obtain ⟨turns,arr⟩ := physical.arrange
    obtain ⟨jump,eq,_⟩ := opt.jump physical arr proc.nonneg front
    have valid : Pins.stage ball axis policy (revised ball axis split pick flags).next jump.next := by
      rw [eq]
      exact ⟨_,opt.physical physical arr proc.nonneg,start turns arr⟩
    obtain ⟨round,same,out⟩ := (jump.pay.charge (revised_bills _ _ _ _ _)).round proc notFrozen
      front.paths front.fresh front.clear
    refine ⟨round,.inr ?_⟩
    rw [same,out]
    exact .inr ⟨jump.next,jump.front proc.nonneg,valid,jump.bills⟩
  obtain ⟨round,success⟩ := (Pins.reopens step).advances current edges proc next notFrozen
  exact ⟨round,.inr success⟩

def Pins.Terminal (pins : Pins plan) (ball : Ball.Complex V) (choices : pins.Choices ball) :=
  ∀ idx slot, 0 < fraction (pins.tariff ball idx) slot → ∀ dir,
    rim ball (pins.keyEnd ball idx dir) (choices idx slot)

theorem Pins.Terminal.frozen {pins : Pins plan} {choices : pins.Choices ball}
    (terminal : pins.Terminal ball choices) (opt : pins.Options ball axis split choices)
    (physical : pins.Physical ball axis) (nonneg : ∀ path, 0 ≤ batch.w path)
    {turns} (arr : pins.Arranged ball axis turns) :
    Frozen ball axis (pins.after ball turns choices).next := by
  let child := pins.child ball turns choices
  apply ((opt.physical physical arr nonneg).frozen (plan.nonneg nonneg)).mpr
  by_contra ne
  let idx : Fin (child.size ball) := ⟨0,Nat.pos_of_ne_zero ne⟩
  obtain ⟨inside,port,hit,dir,eq⟩ := child.specification ball idx
  apply inside.2.2
  rw [← eq,← hit.1]
  exact terminal _ _ (Pins.sends hit).2 dir

theorem Layout.two_rounds (layout : Layout ball axis split pick) (long : LongConstruction ball)
    {choices : (layout.pins flags).Choices ball} (opt : (layout.pins flags).Options ball axis split choices)
    (terminal : (layout.pins flags).Terminal ball choices) : Ball.Run ball axis := by
  let stop : Pins.Policy V := fun {_} {plan} _ => Frozen ball axis plan.next
  refine layout.run_after long opt (policy:=stop) ?_ ?_
  · intro turns arr
    exact terminal.frozen opt (layout.physical long flags)
      (show Process ball axis split (first ball axis split) from .init).nonneg arr
  intro _ _ _ _ _ _ frozen _ openNext
  exact (openNext frozen).elim

def Continuation (ball : Ball.Complex V) (axis : Tet V) :=
  ∃ split pick, ∃ layout : Layout ball axis split pick,
    let pins := layout.pins (mask ball axis split)
    ∃ choices : pins.Choices ball, pins.Options ball axis split choices ∧
      (pins.Terminal ball choices ∨ ∃ policy : Pins.Policy V,
        (∀ turns, pins.Arranged ball axis turns → policy (pins.child ball turns choices)) ∧
        Pins.Extend ball axis split policy)

theorem Continuation.run (available : Continuation ball axis) (long : LongConstruction ball) : Ball.Run ball axis := by
  obtain ⟨split,pick,layout,choices,opt,rest⟩ := available
  rcases rest with terminal|⟨policy,start,step⟩
  · exact layout.two_rounds long opt terminal
  exact layout.run_after long opt (policy:=policy) start step

def DeepCases (ball : Ball.Complex V) :=
  ∀ block ∈ ball.blocks, ∀ side : Pair, Inside ball block side.1 →
    let axis := axes block side
    ¬ Direct ball axis → Deep ball axis → Continuation ball axis

theorem exceptions_of_next (long : LongConstruction ball) (cases : DeepCases ball) : DoubleExceptions ball := by
  intro block belongs side inside notDirect
  by_cases shallow : OneLayer ball (axes block side)
  · exact shallow.run long
  exact (cases block belongs side inside notDirect (deep_iff.mpr shallow)).run long

end CFMP7.Flow.DoubleStep

namespace CFMP7.Assembly
open Ball Flow Flow.DoubleStep Combinatorics Winding
open scoped Classical

theorem routed_of_double_next (level : Level) (long : LongConstruction level.ball)
    (single : ∀ point, Mesh level.ball point → SingleCritical level.ball point)
    (more : letI := level.finite; DeepCases level.ball) : RoutedLevel level := by
  letI := level.finite
  exact ⟨long.shell,exceptions_of_next long more,single⟩

end CFMP7.Assembly
