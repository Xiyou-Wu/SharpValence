import Lean_Code.Foundations.Flow.DoubleNextLedger

noncomputable section
namespace CFMP7.Flow.DoubleStep.Pins
open Ball Finset Schedule.Successors
open scoped Classical

variable {V : Type} [Fintype V] {batch : Batch V} {plan : Schedule batch}
  (pins : Pins plan) (ball : Ball.Complex V)

def activePairs : Finset (V × V) := univ.filter fun pair =>
  inner ball pair.1 pair.2 ∧ ∃ port, pins.Feeds pair.1 pair.2 port

abbrev size := Fintype.card ↥(pins.activePairs ball)

def key := Fintype.equivFin ↥(pins.activePairs ball)

def point (idx : Fin (pins.size ball)) := ((pins.key ball).symm idx).val

theorem unique : Function.Injective (pins.point ball) :=
  fun _ _ eq => (pins.key ball).symm.injective (Subtype.ext eq)

theorem specification (idx : Fin (pins.size ball)) :
    inner ball (pins.point ball idx).1 (pins.point ball idx).2 ∧
    ∃ port, pins.Feeds (pins.point ball idx).1 (pins.point ball idx).2 port :=
  (mem_filter.mp ((pins.key ball).symm idx).property).2

def keyEnd (idx : Fin (pins.size ball)) (rev : Bool) :=
  if rev then (pins.point ball idx).2 else (pins.point ball idx).1

def label (port : plan.Port) (rev : Bool) : Option (Fin (pins.size ball)) :=
  if mem : (pins.root port rev,plan.lands port) ∈ pins.activePairs ball then
    if value (plan.inlet port) ≠ 0 then some (pins.key ball ⟨_,mem⟩) else none
  else none

theorem label_iff (port : plan.Port) (rev : Bool) (idx : Fin (pins.size ball)) :
    pins.label ball port rev = some idx ↔
    value (plan.inlet port) ≠ 0 ∧ (pins.root port rev,plan.lands port) = pins.point ball idx := by
  by_cases mem : (pins.root port rev,plan.lands port) ∈ pins.activePairs ball
  · rw [label,dif_pos mem]
    split
    · rename_i pos
      rw [Option.some.injEq,← (pins.key ball).symm.injective.eq_iff,Equiv.symm_apply_apply,
        ← Subtype.val_inj,and_iff_right pos]
      rfl
    simp_all
  rw [label,dif_neg mem]
  simp [show (pins.root port rev,plan.lands port) ≠ pins.point ball idx from
    fun eq => mem (eq.symm ▸ ((pins.key ball).symm idx).property)]

abbrev Turns (batch : Batch V) := ∀ path : batch.Path, Fin ((batch.mid path).length+1) → Bool

def branch (turns : Turns batch) : plan.Successors (pins.size ball) where
  flip := turns
  toEdge := fun idx slot rev => pins.label ball (idx,slot) rev

variable (turns : Turns batch)

theorem separate : (pins.branch ball turns).separated := by
  intro port idx one two
  have eq := ((pins.label_iff ball port false idx).mp one).2.trans
    ((pins.label_iff ball port true idx).mp two).2.symm
  exact pins.opposite port false (congrArg Prod.fst eq)

theorem funds_iff (idx : Fin (pins.size ball)) (port : plan.Port) :
    (pins.branch ball turns).funds idx port ↔
    pins.Feeds (pins.point ball idx).1 (pins.point ball idx).2 port := by
  change (pins.label ball port false = some idx ∨ pins.label ball port true = some idx) ↔ _
  rw [label_iff,label_iff]
  constructor
  · rintro (⟨pos,eq⟩|⟨pos,eq⟩)
    · exact ⟨⟨congrArg Prod.snd eq,pos⟩,false,congrArg Prod.fst eq⟩
    exact ⟨⟨congrArg Prod.snd eq,pos⟩,true,congrArg Prod.fst eq⟩
  rintro ⟨⟨land,pos⟩,dir,eq⟩
  cases dir
  · exact .inl ⟨pos,Prod.ext eq land⟩
  exact .inr ⟨pos,Prod.ext eq land⟩

def tariff (idx : Fin (pins.size ball)) : Row :=
  let used := (pins.specification ball idx).2
  pins.quote used.choose used.choose_spec.2.choose

theorem funded (idx : Fin (pins.size ball)) (edge : Flow.Edge)
    (amount : pins.Amount (pins.point ball idx).1 (pins.point ball idx).2 edge.2)
    (prices : pins.Prices (pins.point ball idx).1 (pins.point ball idx).2 edge.1) :
    (pins.branch ball turns).covers (pins.tariff ball) idx edge := by
  have used := (pins.specification ball idx).2.choose_spec
  refine ⟨(prices _ used.1 _ used.2.choose_spec).symm,?_⟩
  simp only [funds_iff]
  exact amount

variable [DecidableEq V]

theorem slots (book : pins.Ledger) (nonneg : ∀ path, 0 ≤ batch.w path) (fresh : plan.Fresh) :
    ∃ index : Fin (pins.size ball) → Fin book.pay.out.length, Function.Injective index ∧
      ∀ idx, (pins.branch ball turns).covers (pins.tariff ball) idx (book.pay.out.get (index idx)) := by
  choose pick named good using fun idx => book.claim nonneg fresh (pins.specification ball idx).2
  have inject : Function.Injective pick := by
    intro first second eq
    apply pins.unique ball
    exact (named first).symm.trans ((congrArg (fun pos => (book.labels.get pos).1) eq).trans (named second))
  rw [← book.erase]
  let index := fun idx => Fin.cast (List.length_map (f:=Prod.snd) (as:=book.labels)).symm (pick idx)
  refine ⟨index,?_,?_⟩
  · intro first second eq
    have same := congrArg Fin.val eq
    exact inject (Fin.ext same)
  intro idx
  rw [List.get_eq_getElem,List.getElem_map]
  exact pins.funded ball turns idx _ (good idx).1 (good idx).2

theorem paidBills (book : pins.Ledger) (nonneg : ∀ path, 0 ≤ batch.w path) (fresh : plan.Fresh)
    (choices : Fin (pins.size ball) → Fin 4 → V) :
    ((pins.branch ball turns).next (pins.tariff ball) choices).bills.Subperm book.pay.out := by
  obtain ⟨index,inject,cover⟩ := pins.slots ball turns book nonneg fresh
  exact (pins.separate ball turns).bills choices inject cover

omit [DecidableEq V] in
theorem newTariff (idx : Fin (pins.size ball)) :
    (∃ left right, pins.tariff ball idx = .two left right) ∨
      pins.tariff ball idx = .merge ∨ pins.tariff ball idx = .single := by
  simp only [tariff,quote]
  split_ifs <;> first | exact .inl ⟨_,_,rfl⟩ | exact .inr (.inl rfl) | exact .inr (.inr rfl)

end CFMP7.Flow.DoubleStep.Pins
