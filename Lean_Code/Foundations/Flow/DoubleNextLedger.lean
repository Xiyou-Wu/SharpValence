import Lean_Code.Foundations.Flow.DoubleNextRates

noncomputable section
namespace CFMP7.Flow.DoubleStep.Pins
open Ball Finset
open scoped Classical

variable {V : Type} {batch : Batch V} {plan : Schedule batch} {pins : Pins plan}
  {tip base : V} {port other : plan.Port} {rev back : Bool}

def Amount (pins : Pins plan) (base tip : V) (amount : ℝ) :=
  (∃ port, (∀ test, pins.Feeds base tip test ↔ test = port) ∧ amount = value (plan.inlet port)) ∨
  (∃ port other, port ≠ other ∧ (∀ test, pins.Feeds base tip test ↔ test = port ∨ test = other) ∧
    amount = value (plan.inlet port) + value (plan.inlet other))

def Prices (pins : Pins plan) (base tip : V) (row : Row) :=
  ∀ port, plan.hits tip port → ∀ dir, pins.root port dir = base → pins.quote port dir = row

structure LocalPay (pins : Pins plan) (tip : V) (incoming : List plan.Port)
    (send : List (V × Flow.Edge)) : Prop where
  once : incoming.Nodup
  exactPorts : ∀ port, port ∈ incoming ↔ plan.hits tip port
  fan : incoming.map plan.inlet ≠ [] → Fan (incoming.map plan.inlet) (send.map Prod.snd)
    (((incoming.map plan.inlet).map value).sum)
  owns : ∀ base, (∃ port, pins.Feeds base tip port) → ∃ edge, (base,edge) ∈ send ∧
    pins.Amount base tip edge.2 ∧ pins.Prices base tip edge.1

theorem same_dir (eq : pins.root port rev = pins.root port back) : rev = back := by
  cases rev <;> cases back <;> first | rfl | exact (pins.opposite port _ eq).elim

theorem one_price (hit : plan.hits tip port)
    (only : ∀ test, pins.Feeds (pins.root port rev) tip test → test = port) :
    pins.Amount (pins.root port rev) tip (value (plan.inlet port)) ∧
    pins.Prices (pins.root port rev) tip (pins.quote port rev) := by
  refine ⟨.inl ⟨port,fun test => ⟨only test,?_⟩,rfl⟩,?_⟩
  · rintro rfl
    exact ⟨hit,rev,rfl⟩
  intro test pay dir eq
  obtain rfl := only test ⟨pay,dir,eq⟩
  rw [same_dir eq]

theorem exclusive (only : ∀ test, plan.hits tip test → test = port ∨ test = other)
    (common : pins.root port rev = pins.root other back)
    (apart : pins.root port (!rev) ≠ pins.root other (!back)) :
    ∀ test, pins.Feeds (pins.root port (!rev)) tip test → test = port := by
  rintro test ⟨hit,dir,eq⟩
  refine (only test hit).resolve_right ?_
  rintro rfl
  by_cases same : dir = back
  · rw [same,← common] at eq
    exact pins.opposite _ _ eq
  have flip : dir = !back := by cases dir <;> cases back <;> simp_all
  exact apart (flip ▸ eq.symm)

theorem paired (hit : plan.hits tip port) (also : plan.hits tip other) (diff : port ≠ other)
    (only : ∀ test, plan.hits tip test → test = port ∨ test = other)
    (common : pins.root port rev = pins.root other back)
    (apart : pins.root port (!rev) ≠ pins.root other (!back)) (fits : Fits (plan.inlet port) (plan.inlet other)) :
    ∃ send, pins.LocalPay tip [port,other] send := by
  obtain ⟨side,high,high'⟩ := fits
  have symmOnly := fun test pay => (only test pay).symm
  obtain ⟨merge,single⟩ := pair_quote ((D_pos side).2.1.trans high)
    (shared_mode hit also diff only common apart)
  obtain ⟨merge',single'⟩ := pair_quote ((D_pos side).2.2.trans high')
    (shared_mode also hit diff.symm symmOnly common.symm apart.symm)
  let both := value (plan.inlet port) + value (plan.inlet other)
  let send : List (V × Flow.Edge) := [(pins.root port rev,.merge,both),
    (pins.root port (!rev),.single,value (plan.inlet port)),
    (pins.root other (!back),.single,value (plan.inlet other))]
  refine ⟨send,by simp [diff],?_,?_,?_⟩
  · intro test
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨by rintro (rfl|rfl) <;> assumption,only test⟩
  · intro _
    simpa [send,both] using Fan.pair _ _ side high high'
  rintro base ⟨test,ht,dir,rfl⟩
  have head : pins.Amount (pins.root port rev) tip both ∧ pins.Prices (pins.root port rev) tip .merge := by
    refine ⟨.inr ⟨port,other,diff,fun probe => ⟨fun pair => only probe pair.1,?_⟩,rfl⟩,?_⟩
    · rintro (rfl|rfl)
      · exact ⟨hit,rev,rfl⟩
      exact ⟨also,back,common.symm⟩
    intro probe hp way eq
    rcases only probe hp with rfl|rfl
    · rwa [same_dir eq]
    rwa [same_dir (eq.trans common)]
  rcases only test ht with rfl|rfl
  · by_cases eq : dir = rev
    · subst dir; exact ⟨_,List.mem_cons_self,head⟩
    have flip : dir = !rev := by cases dir <;> cases rev <;> simp_all
    rw [flip]
    have good := one_price hit (exclusive only common apart)
    rw [single] at good
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,good⟩
  by_cases eq : dir = back
  · rw [eq,← common]; exact ⟨_,List.mem_cons_self,head⟩
  have flip : dir = !back := by cases dir <;> cases back <;> simp_all
  rw [flip]
  have good := one_price also (exclusive symmOnly common.symm apart.symm)
  rw [single'] at good
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),good⟩

theorem localPay (cross : pins.Crossed) (binary : plan.Binary) (tip : V) :
    ∃ incoming send, pins.LocalPay tip incoming send := by
  by_cases used : ∃ port, plan.hits tip port
  · obtain ⟨port,hit⟩ := used
    by_cases many : ∃ other, plan.hits tip other ∧ port ≠ other
    · obtain ⟨other,also,diff⟩ := many
      obtain ⟨fits,only⟩ := binary _ _ _ hit also diff
      obtain ⟨rev,back,common,apart⟩ := cross _ _ _ hit also diff
      rcases fits with fits|fits
      · exact ⟨_,paired hit also diff only common apart fits⟩
      exact ⟨_,paired also hit diff.symm (fun test pay => (only test pay).symm) common.symm apart.symm fits⟩
    have only (test) (pay : plan.hits tip test) : test = port :=
      by_contra fun ne => many ⟨test,pay,Ne.symm ne⟩
    obtain ⟨dir,fan⟩ := pins.singleton hit only
    let entry := fun way => (pins.root port way,pins.quote port way,value (plan.inlet port))
    refine ⟨[port],[entry dir,entry (!dir)],by simp,?_,fun _ => by simpa [entry] using fan,?_⟩
    · intro test
      rw [List.mem_singleton]
      exact ⟨by rintro rfl; assumption,only test⟩
    rintro base ⟨test,ht,way,rfl⟩
    obtain rfl := only test ht
    refine ⟨(entry way).2,?_,one_price hit (fun probe pay => only probe pay.1)⟩
    change entry way ∈ _
    cases way <;> cases dir <;> simp
  refine ⟨[],[],List.nodup_nil,fun test => by simp [show ¬plan.hits tip test from fun ht => used ⟨test,ht⟩],
    by simp,?_⟩
  rintro base ⟨port,ht,_⟩
  exact (used ⟨port,ht⟩).elim

structure Ledger (pins : Pins plan) where
  incoming : V → List plan.Port
  send : V → List (V × Flow.Edge)
  valid : ∀ tip, pins.LocalPay tip (incoming tip) (send tip)

def ledger (cross : pins.Crossed) (binary : plan.Binary) : pins.Ledger :=
  let choice := fun tip => localPay cross binary tip
  ⟨fun tip => (choice tip).choose,fun tip => (choice tip).choose_spec.choose,
    fun tip => (choice tip).choose_spec.choose_spec⟩

namespace Ledger
variable (book : pins.Ledger)

def pay : Rebill plan where
  receipt := ⟨book.incoming,fun tip => (book.valid tip).once,fun tip => (book.valid tip).exactPorts⟩
  send := fun tip => (book.send tip).map Prod.snd
  fan := fun tip => (book.valid tip).fan

variable [DecidableEq V]

def labels := plan.added.toList.flatMap fun tip =>
  (book.send tip).map fun entry => ((entry.1,tip),entry.2)

theorem erase : book.labels.map Prod.snd = book.pay.out := by
  rw [labels,List.map_flatMap]
  simp only [List.map_map]
  rfl

include book in
theorem added (nonneg : ∀ path, 0 ≤ batch.w path) (fresh : plan.Fresh) (hit : plan.hits tip port) :
    tip ∈ plan.added := by
  have old : tip ∉ support batch.mid batch.w := hit.1 ▸ fresh port.1 port.2
  refine mem_sdiff.mpr ⟨(through_pos _ _ (plan.nonneg nonneg) tip).mp ?_,old⟩
  change 0 < load plan.next tip
  rw [book.pay.receipt.fresh_amount nonneg old,Schedule.Receipts.recv,List.map_map,
    ← List.sum_toFinset _ (book.pay.receipt.once tip)]
  have pos (test) (mem : test ∈ (book.pay.receipt.incoming tip).toFinset) :
      0 < value (plan.inlet test) := by
    have mass : 0 ≤ edgeMass batch.mid batch.w plan.read test.1 := by
      refine sum_nonneg fun path _ => sum_nonneg fun idx _ => ?_
      split <;> first | apply nonneg | exact le_rfl
    exact lt_of_le_of_ne (mul_nonneg mass (fraction_nonneg _ _))
      ((book.pay.receipt.exact_ports _ _).mp (List.mem_toFinset.mp mem)).2.symm
  exact sum_pos pos ⟨port,List.mem_toFinset.mpr ((book.pay.receipt.exact_ports _ _).mpr hit)⟩

theorem claim (nonneg : ∀ path, 0 ≤ batch.w path) (fresh : plan.Fresh)
    (used : ∃ port, pins.Feeds base tip port) :
    ∃ idx : Fin book.labels.length, (book.labels.get idx).1 = (base,tip) ∧
      pins.Amount base tip (book.labels.get idx).2.2 ∧ pins.Prices base tip (book.labels.get idx).2.1 := by
  obtain ⟨edge,mem,good⟩ := (book.valid tip).owns _ used
  obtain ⟨port,hit,_⟩ := used
  have position : ((base,tip),edge) ∈ book.labels := List.mem_flatMap.mpr
    ⟨tip,mem_toList.mpr (book.added nonneg fresh hit),List.mem_map.mpr ⟨(base,edge),mem,rfl⟩⟩
  obtain ⟨idx,eq⟩ := List.mem_iff_get.mp position
  exact ⟨idx,by rw [eq]; exact ⟨rfl,good⟩⟩

end Ledger
end CFMP7.Flow.DoubleStep.Pins
