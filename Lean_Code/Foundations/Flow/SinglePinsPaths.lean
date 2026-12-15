import Lean_Code.Foundations.Flow.DoubleNext

noncomputable section
namespace CFMP7.Flow.SinglePins
open Ball Curvature DoubleStep Finset Schedule.Successors
open scoped Classical

variable {V : Type} [DecidableEq V] {ball : Ball.Complex V} {src dst : V}
    {batch : Batch V} {plan : Schedule batch} {pins : Pins plan}

structure Physical (ball : Ball.Complex V) (src dst : V) (pins : Pins plan) : Prop where
  aligned : ∀ path, 0 < batch.w path → Pins.Tour ball pins.atEnd src dst
    (batch.mid path) (List.ofFn (plan.read path))
  active : ∀ idx, inner ball (pins.atEnd idx false) (pins.atEnd idx true)
  triangles : ∀ idx slot, face ball (pins.atEnd idx false) (pins.atEnd idx true) (plan.dst idx slot)
  loaded : ∀ idx, 0 < (plan.bill idx).2
  crossed : pins.Crossed
  binary : plan.Binary
  fresh : plan.Fresh
  clear : ∀ idx slot, plan.dst idx slot ≠ src ∧ plan.dst idx slot ≠ dst

namespace Physical
variable (physical : Physical ball src dst pins)
include physical

theorem reads : plan.Reads ball (fun _ => (src,dst)) :=
  fun path pos => ((physical.aligned path pos).chain physical.active physical.triangles).along

variable [Fintype V]

private theorem leg (idx slot dir) (pos : 0 < fraction (plan.row idx) slot) :
    Pins.Leg ball (pins.keyEnd ball) (pins.atEnd idx dir) (plan.dst idx slot)
      (pins.label ball (idx,slot) dir) := by
  cases eq : pins.label ball (idx,slot) dir with
  | some key =>
    have he := ((pins.label_iff ball _ _ _).mp eq).2
    exact ⟨false,congrArg Prod.fst he,congrArg Prod.snd he⟩
  | none =>
    have hit : plan.hits (plan.dst idx slot) (idx,slot) := ⟨rfl,(mul_pos (physical.loaded idx) pos).ne'⟩
    have adj : Adj ball (pins.atEnd idx dir) (plan.dst idx slot) := by
      cases dir
      · exact Wave.front (edge_symm (physical.triangles idx slot))
      exact Wave.front (Wave.turn (physical.triangles idx slot))
    change rim ball _ _
    by_contra no
    have mem : (pins.root (idx,slot) dir,plan.lands (idx,slot)) ∈ pins.activePairs ball :=
      mem_filter.mpr ⟨mem_univ _,⟨adj.1,adj.2,no⟩,(idx,slot),hit,dir,rfl⟩
    rw [Pins.label,dif_pos mem,if_pos hit.2] at eq
    contradiction

private theorem insert {first last : V} {mark : Option (Fin plan.n)}
    (step : Pins.Leg ball pins.atEnd first last mark) :
    ∃ dir, ∀ slot, 0 < (Pins.pieceAt plan mark).share slot → Pins.Tour ball (pins.keyEnd ball)
      first last ((Pins.pieceAt plan mark).insert slot) (pins.labelsAt ball dir slot mark) := by
  cases mark with
  | none => exact ⟨false,fun _ _ => .one step⟩
  | some idx =>
    obtain ⟨dir,rfl,rfl⟩ := step
    exact ⟨dir,fun slot pos => .cons (physical.leg idx slot dir pos)
      (.one (physical.leg idx slot (!dir) pos).reverse)⟩

private theorem place {first : V} {tail : List V} {ids : Fin (tail.length+1) → Option (Fin plan.n)}
    (tour : Pins.Tour ball pins.atEnd first dst tail (List.ofFn ids)) :
    ∃ flip : Fin (tail.length+1) → Bool, Pins.Place ball (pins.keyEnd ball) dst first tail
      (fun idx => Pins.pieceAt plan (ids idx))
      (fun idx slot => pins.labelsAt ball (flip idx) slot (ids idx)) := by
  induction tail generalizing first with
  | nil =>
    rw [List.ofFn_succ,List.ofFn_zero] at tour
    cases tour with
    | one step =>
      obtain ⟨dir,ok⟩ := physical.insert step
      exact ⟨fun _ => dir,by rw [Pins.Place]; exact ok⟩
  | cons mid tail ih =>
    rw [List.ofFn_succ] at tour
    cases tour with
    | cons step rest =>
      obtain ⟨dir,ok⟩ := physical.insert step
      obtain ⟨flip,later⟩ := ih rest
      refine ⟨Fin.cons dir flip,?_⟩
      rw [Pins.Place]
      simpa only [Fin.cons_zero,Fin.cons_succ] using And.intro ok later

def AlignedNext (ball : Ball.Complex V) (src dst : V) (pins : Pins plan) (turns : Pins.Turns batch) :=
  ∀ path, 0 < plan.next.w path → Pins.Tour ball (pins.keyEnd ball) src dst
    (plan.next.mid path) (List.ofFn ((pins.branch ball turns).read path))

theorem arrange (nonneg : ∀ path, 0 ≤ batch.w path) :
    ∃ turns, AlignedNext ball src dst pins turns := by
  have aux (path) : ∃ flip : Fin ((batch.mid path).length+1) → Bool, 0 < batch.w path →
      Pins.Place ball (pins.keyEnd ball) dst src (batch.mid path)
        (fun idx => Pins.pieceAt plan (plan.read path idx))
        (fun idx slot => pins.labelsAt ball (flip idx) slot (plan.read path idx)) := by
    by_cases pos : 0 < batch.w path
    · obtain ⟨flip,ok⟩ := physical.place (physical.aligned path pos)
      exact ⟨flip,fun _ => ok⟩
    exact ⟨fun _ => false,fun hp => (pos hp).elim⟩
  choose turns ok using aux
  refine ⟨turns,fun path pos => ?_⟩
  obtain ⟨parent,good⟩ := positive_child plan nonneg path pos
  have place : Pins.Place ball (pins.keyEnd ball) dst src (batch.mid path.1)
      (plan.plan path.1) ((pins.branch ball turns).word path.1) := by
    have gaps : plan.plan path.1 = fun idx => Pins.pieceAt plan (plan.read path.1 idx) := by
      funext idx
      unfold Schedule.plan sharedPlan
      cases plan.read path.1 idx <;> rfl
    have words : (pins.branch ball turns).word path.1 =
        fun idx slot => pins.labelsAt ball (turns path.1 idx) slot (plan.read path.1 idx) := by
      funext idx slot
      unfold word
      cases plan.read path.1 idx <;> rfl
    rw [gaps,words]
    exact ok _ parent
  rw [read_order]
  exact place.travel path.2 good

theorem nextLoaded (turns : Pins.Turns batch) (idx : Fin (pins.size ball)) :
    0 < edgeMass plan.next.mid plan.next.w (pins.branch ball turns).read idx := by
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

theorem frozen (nonneg : ∀ path, 0 ≤ batch.w path) :
    SingleFrozen ball src dst plan.next ↔ pins.size ball = 0 := by
  obtain ⟨turns,aligned⟩ := physical.arrange nonneg
  have active : ∀ idx, inner ball (pins.keyEnd ball idx false) (pins.keyEnd ball idx true) :=
    fun idx => (pins.specification ball idx).1
  constructor
  · intro stopped
    by_contra ne
    let idx : Fin (pins.size ball) := ⟨0,Nat.pos_of_ne_zero ne⟩
    apply (physical.nextLoaded turns idx).ne'
    refine sum_eq_zero fun path _ => sum_eq_zero fun num _ => ?_
    rcases (plan.nonneg nonneg path).eq_or_lt with zero|pos
    · simp [← zero]
    have empty := ((aligned path pos).frozen active).mp (stopped path pos) _ (List.mem_ofFn.mpr ⟨num,rfl⟩)
    simp [empty]
  intro zero path pos
  apply ((aligned path pos).frozen active).mpr
  rintro (_|idx) _
  · rfl
  exact (Nat.not_lt_zero _ (lt_of_lt_of_eq idx.isLt zero)).elim

end Physical
end CFMP7.Flow.SinglePins
