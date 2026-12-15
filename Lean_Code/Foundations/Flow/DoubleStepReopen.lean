import Lean_Code.Foundations.Flow.DoubleStepCharges

noncomputable section
namespace CFMP7.Flow.DoubleStep
open Ball Combinatorics Finset Schedule.Successors
open scoped Classical

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v : Tet V} {f : Split V}
  {B : Batch V} {s : Schedule B} {es : List Flow.Edge}

def readsAt (D : Ball.Complex V) (v : Tet V) (s : Schedule B) :=
  s.Reads D (fun k => Ball.ends v (B.tag k))

structure OpenFront (D : Ball.Complex V) (v : Tet V) (f : Split V) (s : Schedule B) : Prop where
  paths : readsAt D v s
  fresh : s.Fresh
  clear : s.Avoids v f
  binary : s.Binary

structure Rebill (s : Schedule B) where
  receipt : s.Receipts
  send : V → List Flow.Edge
  fan : ∀ i, receipt.recv i ≠ [] → Fan (receipt.recv i) (send i) ((receipt.recv i).map value).sum

def Rebill.charge (r : Rebill s) (h : s.bills.Subperm es) : s.Charges es :=
  ⟨r.receipt,h,r.send,r.fan⟩

def Rebill.out (r : Rebill s) := s.added.toList.flatMap r.send

structure Jump (D : Ball.Complex V) (v : Tet V) (f : Split V) (s : Schedule B) where
  n : ℕ
  branch : s.Successors n
  tariff : Fin n → Row
  dst : Fin n → Fin 4 → V
  pay : Rebill s
  index : Fin n → Fin pay.out.length
  unique : Function.Injective index
  separate : branch.separated
  funded : ∀ b, branch.covers tariff b (pay.out.get (index b))
  localPath : ∀ p, 0 < B.w p → Ready D dst (Ball.ends v (B.tag p)).2 (Ball.ends v (B.tag p)).1
    (B.mid p) (s.plan p) (branch.word p)
  away : ∀ b k, dst b k ∉ Set.range v ∧ dst b k ∉ old f ∧ dst b k ∉ support B.mid B.w
  different : ∀ b k e l, 0 < fraction (s.row e) l → dst b k ≠ s.dst e l
  paired : (branch.next tariff dst).Binary

def Jump.next (j : Jump D v f s) := j.branch.next j.tariff j.dst

theorem Jump.bills (j : Jump D v f s) : j.next.bills.Subperm j.pay.out :=
  j.separate.bills j.dst j.unique j.funded

theorem Jump.front (j : Jump D v f s) (hw : ∀ p, 0 ≤ B.w p) : OpenFront D v f j.next := by
  refine ⟨j.branch.reads (a:=fun k => Ball.ends v (B.tag k)) j.tariff hw j.localPath,?_,
    fun b k => ⟨(j.away b k).1,(j.away b k).2.1⟩,j.paired⟩
  intro b k hi
  have hp : 0 < load s.next (j.dst b k) := (through_pos _ _ (s.nonneg hw) _).mpr hi
  have zero (e l) : (if s.dst e l = j.dst b k then fraction (s.row e) l else 0) = 0 := by
    split
    · rename_i he
      exact le_antisymm (le_of_not_gt (fun ht => j.different b k e l ht he.symm)) (fraction_nonneg _ _)
    rfl
  rw [s.received] at hp
  simp only [zero,sum_const_zero,mul_zero,add_zero] at hp
  exact (j.away b k).2.2 ((through_pos _ _ hw _).mp hp)

abbrev Invariant (V : Type) := ∀ B : Batch V, Schedule B → Prop

def Reopens (D : Ball.Complex V) (v : Tet V) (f : Split V) (I : Invariant V) :=
  ∀ B (s : Schedule B), Process D v f B → OpenFront D v f s → I B s →
    ¬ Frozen D v B → ¬ Frozen D v s.next → ∃ j : Jump D v f s, I s.next j.next

def Running (D : Ball.Complex V) (v : Tet V) (f : Split V) (I : Invariant V) (B : Batch V)
    (es : List Flow.Edge) := Frozen D v B ∨
    ∃ s : Schedule B, OpenFront D v f s ∧ I B s ∧ s.bills.Subperm es

theorem Reopens.advances {I : Invariant V} (h : Reopens D v f I) :
    Advances D v f (Running D v f I) := by
  apply advances_of_charges
  intro B es hp hr hn
  obtain ⟨s,hs,hi,hb⟩ := hr.resolve_left hn
  by_cases hz : Frozen D v s.next
  · exact ⟨s,(hs.binary.charges hb).some,hs.paths,hs.fresh,hs.clear,.inl hz⟩
  obtain ⟨j,hj⟩ := h B s hp hs hi hn hz
  exact ⟨s,j.pay.charge hb,hs.paths,hs.fresh,hs.clear,
    .inr ⟨j.next,j.front hp.nonneg,hj,j.bills⟩⟩

variable [Fintype V] {d : Map4 V}

theorem Layout.openFront (h : Layout D v f d) (hl : LongConstruction D) :
    OpenFront D v f (schedule D v f d) :=
  ⟨h.legal.reads,h.fresh hl,h.avoids hl,h.binary hl⟩

theorem Layout.run (h : Layout D v f d) (hl : LongConstruction D) {I : Invariant V}
    (hi : I (first D v f) (schedule D v f d)) (hr : Reopens D v f I) : Ball.Run D v := by
  apply run_of_layers (b:=paid) (c:=paid) (h.toCore.seed hl) _ hr.advances
  exact .inr ⟨_,h.openFront hl,hi,bills _ _ _ _⟩

theorem Layout.round (h : Layout D v f d) (hl : LongConstruction D)
    (hn : ¬ Frozen D v (first D v f)) :
    ∃ r : Round D v f (first D v f) (doubleSeed paid paid), r.s = schedule D v f d := by
  obtain ⟨r,he,_⟩ := (h.charges hl).some.round .init hn h.legal.reads (h.fresh hl) (h.avoids hl)
  exact ⟨r,he⟩

end CFMP7.Flow.DoubleStep
