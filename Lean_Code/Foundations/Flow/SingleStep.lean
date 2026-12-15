import Lean_Code.Foundations.Flow.SingleStepSeed
import Lean_Code.Foundations.Flow.ShellCritical

namespace CFMP7.Flow.Wave
open Ball Combinatorics Spokes
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V}
  {src dst : V} {marks : Fin 7 → V} {pick : I → Fin 4 → V}
  {batch : Batch V} {core : Set V} {bills : List Flow.Edge} {rep : V → V3}

inductive Reached (D : Ball.Complex V) (src dst : V) :
    {core : Set V} → {batch : Batch V} → Frame D core src dst batch → List Flow.Edge → Prop
  | spoke {marks pick} (initial : Start D src dst marks pick)
      (paid : initial.firstMenu.plan.Charges singleSeed) : Reached D src dst initial.second paid.next
  | more {core batch bills} {frame : Frame D core src dst batch}
      (past : Reached D src dst frame bills) (hw : ∀ path, 0 ≤ batch.w path)
      (live : ¬SingleFrozen D src dst batch) (menu : frame.Menu)
      (paid : menu.plan.Charges bills) : Reached D src dst (menu.advance hw) paid.next

def Unpaid (D : Ball.Complex V) (src dst : V) :=
  ∃ (core : Set V) (batch : Batch V) (frame : Frame D core src dst batch) (bills : List Flow.Edge),
    Reached D src dst frame bills ∧ (∀ path, 0 ≤ batch.w path) ∧ (∑ path, batch.w path) = 1 ∧
      ¬SingleFrozen D src dst batch ∧ ∀ menu : frame.Menu, ¬Nonempty (menu.plan.Charges bills)

def Running (D : Ball.Complex V) (src dst : V) (batch : Batch V) (bills : List Flow.Edge) :=
  (∃ marks pick, Start D src dst marks pick ∧ batch = sevenBatch marks ∧ bills = singleSeed) ∨
    ∃ (core : Set V) (frame : Frame D core src dst batch), Reached D src dst frame bills

theorem advances (paid : ¬Unpaid D src dst) : SingleAdvances D src dst (Running D src dst) := by
  intro batch bills hw mass run live
  rcases run with ⟨marks,pick,initial,rfl,rfl⟩ | ⟨core,frame,past⟩
  · obtain ⟨charge⟩ := initial.layout.charges
    exact ⟨initial.firstMenu.plan,charge,initial.firstMenu.reads,initial.firstMenu.fresh,
      .inr ⟨_,initial.second,.spoke initial charge⟩⟩
  have pay : ∃ menu : frame.Menu, Nonempty (menu.plan.Charges bills) := by
    by_contra! hn
    exact paid ⟨core,batch,frame,bills,past,hw,mass,live,fun menu ⟨charge⟩ => (hn menu).false charge⟩
  obtain ⟨menu,⟨charge⟩⟩ := pay
  exact ⟨menu.plan,charge,menu.reads,menu.fresh,.inr ⟨_,menu.advance hw,.more past hw live menu charge⟩⟩

theorem routes (hl : LongConstruction D) (q : Qualified D) (hi : inner D src dst)
    (paid : ¬Unpaid D src dst) : SingleRoutes D src dst := by
  refine single_of_layers q hi ?_
  intro marks inj faces
  obtain ⟨pick,initial⟩ := start_of_seven hl q inj faces
  exact ⟨Running D src dst,.inl ⟨_,_,initial,rfl,rfl⟩,advances paid⟩

theorem critical_or_unpaid (hl : LongConstruction D) (q : Qualified D) (rep : V → V3) :
    SingleCritical D rep ∨ ∃ src dst, Nested D src dst ∧ Longest D rep src dst ∧
      ¬SingleRoutes D src dst ∧ Unpaid D src dst := by
  by_cases critical : SingleCritical D rep
  · exact .inl critical
  unfold SingleCritical at critical
  push Not at critical
  obtain ⟨src,dst,nested,longest,bad⟩ := critical
  exact .inr ⟨_,_,nested,longest,bad,by by_contra hn; exact bad (routes hl q nested.1.1 hn)⟩

theorem Start.secondPaid (initial : Start D src dst marks pick) (hl : LongConstruction D)
    (menu : initial.second.Menu) (prices : menu.PairPrices) (distinct : menu.Distinct)
    (slot : Fin initial.firstMenu.count → Fin bills.length) (inj : Function.Injective slot)
    (tickets : ∀ idx, initial.firstMenu.moves.covers menu.rows idx (bills.get (slot idx))) :
    Nonempty (menu.plan.Charges bills) := by
  apply (initial.secondBinary hl menu prices distinct).charges
  exact initial.firstMenu.separated.bills menu.pick inj tickets

abbrev Rule (D : Ball.Complex V) (src dst : V) :=
  ∀ {core : Set V} {batch : Batch V}, Frame D core src dst batch → List Flow.Edge → Prop

def Preserves (policy : Rule D src dst) :=
  ∀ ⦃core : Set V⦄ ⦃batch : Batch V⦄ (frame : Frame D core src dst batch) (bills : List Flow.Edge),
    Reached D src dst frame bills → policy frame bills → ∀ hw : (∀ path, 0 ≤ batch.w path),
      (∑ path, batch.w path) = 1 → ¬SingleFrozen D src dst batch →
        ∃ (menu : frame.Menu) (paid : menu.plan.Charges bills), policy (menu.advance hw) paid.next

def Chosen (policy : Rule D src dst) (batch : Batch V) (bills : List Flow.Edge) :=
  SingleFrozen D src dst batch ∨ ∃ (core : Set V) (frame : Frame D core src dst batch),
    Reached D src dst frame bills ∧ policy frame bills

theorem Start.chosenAdvances (initial : Start D src dst marks pick)
    (charge : initial.firstMenu.plan.Charges singleSeed) {policy : Rule D src dst}
    (preserve : Preserves policy) (ready : Chosen policy initial.firstMenu.plan.next charge.next) :
    SingleAdvances D src dst (fun batch bills =>
      (batch = sevenBatch marks ∧ bills = singleSeed) ∨ Chosen policy batch bills) := by
  intro batch bills hw mass run live
  rcases run with ⟨rfl,rfl⟩ | frozen | ⟨_,frame,past,valid⟩
  · exact ⟨initial.firstMenu.plan,charge,initial.firstMenu.reads,initial.firstMenu.fresh,.inr ready⟩
  · exact (live frozen).elim
  obtain ⟨menu,paid,valid'⟩ := preserve frame bills past valid hw mass live
  exact ⟨menu.plan,paid,menu.reads,menu.fresh,
    .inr (.inr ⟨_,menu.advance hw,.more past hw live menu paid,valid'⟩)⟩

inductive LastStep (base : Frame D core src dst batch) (tickets : List Flow.Edge) :
    {nextCore : Set V} → {nextBatch : Batch V} → Frame D nextCore src dst nextBatch → List Flow.Edge → Prop
  | here : LastStep base tickets base tickets
  | done {nextCore nextBatch} {frame : Frame D nextCore src dst nextBatch} {bills : List Flow.Edge}
      (stop : SingleFrozen D src dst nextBatch) : LastStep base tickets frame bills

theorem Start.secondChosen (initial : Start D src dst marks pick) (hl : LongConstruction D)
    (charge : initial.firstMenu.plan.Charges singleSeed) (menu : initial.second.Menu)
    (prices : menu.PairPrices) (distinct : menu.Distinct)
    (slot : Fin initial.firstMenu.count → Fin charge.next.length) (inj : Function.Injective slot)
    (tickets : ∀ idx, initial.firstMenu.moves.covers menu.rows idx (charge.next.get (slot idx)))
    (frozen : SingleFrozen D src dst menu.plan.next) :
    ∃ policy : Rule D src dst, Preserves policy ∧ Chosen policy initial.firstMenu.plan.next charge.next := by
  obtain ⟨paid⟩ := initial.secondPaid hl menu prices distinct slot inj tickets
  refine ⟨fun {_ _} frame bills => LastStep initial.second charge.next frame bills,?_,
    .inr ⟨_,initial.second,.spoke initial charge,.here⟩⟩
  intro core batch frame bills past valid hw mass live
  cases valid with
  | here => exact ⟨menu,paid,.done frozen⟩
  | done stop => exact (live stop).elim

def StartsPaid (D : Ball.Complex V) (src dst : V) :=
  ∀ marks : Fin 7 → V, Function.Injective marks → (∀ idx, face D src dst (marks idx)) →
    ∃ (pick : I → Fin 4 → V) (initial : Start D src dst marks pick)
      (charge : initial.firstMenu.plan.Charges singleSeed) (policy : Rule D src dst),
        Preserves policy ∧ Chosen policy initial.firstMenu.plan.next charge.next

theorem critical_of_policy (q : Qualified D)
    (paid : ∀ src dst, Nested D src dst → Longest D rep src dst → StartsPaid D src dst) :
    SingleCritical D rep := by
  intro src dst nested longest
  apply single_of_layers q nested.1.1
  intro marks inj faces
  obtain ⟨pick,initial,charge,policy,preserve,ready⟩ := paid src dst nested longest marks inj faces
  exact ⟨fun batch bills => (batch = sevenBatch marks ∧ bills = singleSeed) ∨ Chosen policy batch bills,
    .inl ⟨rfl,rfl⟩,initial.chosenAdvances charge preserve ready⟩

theorem control_of_paid (hl : LongConstruction D) (q : Qualified D) (hp : Representative D rep)
    (paid : ∀ src dst, Nested D src dst → Longest D rep src dst → ¬Unpaid D src dst)
    (double : DoubleExceptions D) : Ball.Controlled D rep := by
  apply Winding.Cut.control_shell_critical q hl.shell hp _ double
  exact fun src dst nested longest => routes hl q nested.1.1 (paid src dst nested longest)

end
end CFMP7.Flow.Wave
