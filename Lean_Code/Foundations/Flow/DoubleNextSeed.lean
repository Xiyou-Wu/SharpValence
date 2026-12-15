import Lean_Code.Foundations.Flow.DoubleNextJump

noncomputable section
namespace CFMP7.Flow.DoubleStep
open Ball Finset Combinatorics
open scoped Classical

variable {V : Type} {ball : Ball.Complex V} {axis : Tet V} {split : Split V} {pick : Map4 V}
  {firstAxis secondAxis : Axis V} {marks : Marks V} {left right : Arm} {slot other : Fin 4}

def endAt (pair : V × V) (dir : Bool) := if dir then pair.2 else pair.1

def AdjacentWaist (ball : Ball.Complex V) (firstAxis secondAxis : Axis V) (marks : Marks V) (arm : Arm) :=
  ∃ side, Adj ball (secondAxis side) (marks arm.1) ∧ inner ball (firstAxis arm.2) (secondAxis side)

def mask (ball : Ball.Complex V) (axis : Tet V) (split : Split V) : Slot → Bool
  | .inl arm => decide (AdjacentWaist ball (lhs axis) (rhs axis) split.x arm)
  | .inr (.inl arm) => decide (AdjacentWaist ball (rhs axis) (lhs axis) split.y arm)
  | .inr (.inr _) => true

def rootDir (arm : Arm) : Bool := decide (arm.2 = 1)

def ActiveArm (ball : Ball.Complex V) (firstAxis secondAxis : Axis V) (marks : Marks V)
    (side across : Fin 2) := ∃ num, Adj ball (secondAxis across) (marks num) ∧
      inner ball (firstAxis side) (marks num)

def hintAt (ball : Ball.Complex V) (axis : Tet V) (split : Split V) : Slot → Fin 4 → Option Bool
  | .inl arm, _ | .inr (.inl arm), _ => some (rootDir arm)
  | .inr (.inr num), pos =>
    if pos = 2 then
      if ActiveArm ball (lhs axis) (rhs axis) split.x (pair num).1 (pair num).2 then some false else none
    else if ActiveArm ball (rhs axis) (lhs axis) split.y (pair num).2 (pair num).1 then some true else none

def retag (flags : Slot → Bool) (label : Slot) : Flow.Edge :=
  match (ticket label).1 with
  | .nearPrivate => (near (flags label),(ticket label).2)
  | _ => ticket label

def bits (flags : Slot → Bool) (embed : Arm → Slot) : Fin 4 → Bool :=
  ![flags (embed (0,0)),flags (embed (0,1)),flags (embed (1,0)),flags (embed (1,1))]

def budget (flags : Slot → Bool) := doubleSeed (bits flags Sum.inl) (bits flags (Sum.inr ∘ Sum.inl))

theorem budget_eq (flags : Slot → Bool) : book.map (retag flags) = budget flags := by rfl

def revised (ball : Ball.Complex V) (axis : Tet V) (split : Split V) (pick : Map4 V) (flags : Slot → Bool) :
    Schedule (first ball axis split) :=
  { schedule ball axis split pick with
    row := fun idx => (retag flags ((number (live ball axis split)).symm idx).val).1 }

variable {flags : Slot → Bool}

theorem revised_bill (idx : Fin (Fintype.card ↥(live ball axis split))) :
    (revised ball axis split pick flags).bill idx = retag flags ((number (live ball axis split)).symm idx).val := by
  refine Prod.ext rfl ?_
  refine (congrArg Prod.snd (bill (D:=ball) (v:=axis) (f:=split) (d:=pick) idx)).trans ?_
  unfold retag
  split <;> rfl

theorem revised_bills (ball : Ball.Complex V) (axis : Tet V) (split : Split V) (pick : Map4 V)
    (flags : Slot → Bool) : (revised ball axis split pick flags).bills.Subperm (budget flags) := by
  let fromLive : Fin (Fintype.card ↥(live ball axis split)) → Slot :=
    fun idx => ((number (live ball axis split)).symm idx).val
  have inj : Function.Injective fromLive := Subtype.val_injective.comp (number _).symm.injective
  obtain ⟨rest,perm,sub⟩ := ((nodup_toList univ).map inj).subperm
    (show univ.toList.map fromLive ⊆ book from fun _ _ => full_book _)
  rw [← budget_eq,Schedule.bills,show (revised ball axis split pick flags).bill = retag flags ∘ fromLive from
    funext (revised_bill (ball:=ball) (axis:=axis) (split:=split) (pick:=pick) (flags:=flags)),← List.map_map]
  exact ⟨_,perm.map _,sub.map _⟩

theorem revise_live (label : Slot) (pos : Fin 4) :
    value (retag flags label,pos) ≠ 0 ↔ value (ticket label,pos) ≠ 0 := by
  unfold retag
  split
  · rename_i eq
    simp only [value,eq,mul_ne_zero_iff]
    have yes (bit : Bool) : fraction (near bit) pos ≠ 0 := by
      refine (mul_pos (rate_bounds _).1 (inv_pos.mpr ?_)).ne'
      cases bit <;> fin_cases pos <;> norm_num [near,cost]
    simp [yes _,show fraction .nearPrivate pos ≠ 0 from yes true]
  exact Iff.rfl

theorem revise_high (label : Slot) (pos : Fin 4) (high : 4.670 ≤ cost (ticket label).1 pos) :
    cost (retag flags label).1 pos = cost (ticket label).1 pos := by
  unfold retag
  split
  · rename_i eq
    rw [eq] at high ⊢
    cases flags label <;> fin_cases pos <;> first | rfl | norm_num [cost] at high
  rfl

theorem to_original {tip : V} {port : (revised ball axis split pick flags).Port}
    (hit : (revised ball axis split pick flags).hits tip port) :
    (schedule ball axis split pick).hits tip port := by
  refine ⟨hit.1,?_⟩
  unfold Schedule.inlet
  rw [bill]
  apply (revise_live (flags:=flags) _ _).mp
  have ok := hit.2
  unfold Schedule.inlet at ok
  rwa [revised_bill] at ok

theorem transfer {port : (revised ball axis split pick flags).Port} {bound : ℝ} (lower : 4.670 ≤ bound)
    (high : bound ≤ factor ((schedule ball axis split pick).inlet port)) :
    bound ≤ factor ((revised ball axis split pick flags).inlet port) := by
  change bound ≤ cost (ticket ((number (live ball axis split)).symm port.1).val).1 port.2 at high
  exact high.trans_eq (revise_high (flags:=flags) _ _ (lower.trans high)).symm

variable [Fintype V]

theorem Layout.revisedBinary (layout : Layout ball axis split pick) (long : LongConstruction ball) :
    (revised ball axis split pick flags).Binary := by
  intro tip one two hit also diff
  obtain ⟨fit,only⟩ := layout.binary long tip one two (to_original hit) (to_original also) diff
  refine ⟨?_,fun probe pay => only _ (to_original pay)⟩
  rcases fit with ⟨side,high,next⟩|⟨side,high,next⟩
  · exact .inl ⟨side,transfer (D_pos _).2.1 high,transfer (D_pos _).2.2 next⟩
  exact .inr ⟨side,transfer (D_pos _).2.1 high,transfer (D_pos _).2.2 next⟩

def Layout.pins (layout : Layout ball axis split pick) (flags : Slot → Bool) :
    Pins (revised ball axis split pick flags) where
  atEnd := fun idx => endAt (ends axis split ((number (live ball axis split)).symm idx).val)
  distinct := fun _ => (layout.legal.edge _).1
  hint := fun idx => hintAt ball axis split ((number (live ball axis split)).symm idx).val

theorem Panel.corner (panel : Panel ball firstAxis secondAxis marks) {src dst : Fin 4 → V}
    (one : Offer ball firstAxis secondAxis marks left src)
    (two : Offer ball firstAxis secondAxis marks right dst) (same : src slot = dst other)
    (diff : left ≠ right) :
    ∃ dir back, endAt (armPair firstAxis marks left) dir = endAt (armPair firstAxis marks right) back ∧
      endAt (armPair firstAxis marks left) (!dir) ≠ endAt (armPair firstAxis marks right) (!back) := by
  have eq := one.same two same
  have apart : marks left.1 ≠ marks right.1 := fun he => diff (Prod.ext (panel.inj he) eq)
  refine ⟨rootDir left,rootDir right,?_⟩
  rw [rootDir,rootDir,armPair,armPair,eq]
  generalize right.2 = side
  fin_cases side <;> exact ⟨rfl,apart⟩

theorem Layout.corner (layout : Layout ball axis split pick) (long : LongConstruction ball)
    {one two : Slot} (liveOne : one ∈ live ball axis split) (liveTwo : two ∈ live ball axis split)
    (same : pick one slot = pick two other) (paidOne : value (ticket one,slot) ≠ 0)
    (paidTwo : value (ticket two,other) ≠ 0) (diff : (one,slot) ≠ (two,other)) :
    ∃ dir back, endAt (ends axis split one) dir = endAt (ends axis split two) back ∧
      endAt (ends axis split one) (!dir) ≠ endAt (ends axis split two) (!back) := by
  have equal := layout.zone long liveOne liveTwo same
  have left := layout.choice _ liveOne
  have right := layout.choice _ liveTwo
  rcases one with arm|(arm|arm) <;> rcases two with next|(next|next) <;>
    simp only [DoubleStep.zone] at equal <;> try contradiction
  · apply layout.first.corner (left:=arm) (right:=next) (slot:=slot) (other:=other) left right same
    rintro rfl
    rw [Choice] at left
    exact diff (Prod.ext rfl (left.1 same))
  · apply layout.second.corner (left:=arm) (right:=next) (slot:=slot) (other:=other) left right same
    rintro rfl
    rw [Choice] at left
    exact diff (Prod.ext rfl (left.1 same))
  have high := (layout.shared long liveOne liveTwo same paidOne paidTwo diff).1
  fin_cases slot <;> norm_num [ticket,cost] at high

theorem Layout.physical (layout : Layout ball axis split pick) (long : LongConstruction ball)
    (flags : Slot → Bool) : (layout.pins flags).Physical ball axis := by
  have leg (label) : Pins.Leg ball (layout.pins flags).atEnd (ends axis split label).1
      (ends axis split label).2 (read (live ball axis split) label) := by
    by_cases mem : label ∈ live ball axis split
    · rw [read,dif_pos mem,Pins.Leg]
      refine ⟨false,?_⟩
      simp [Layout.pins,endAt]
    rw [read,dif_neg mem,Pins.Leg]
    exact Classical.byContradiction fun hn => mem (live_iff.mpr
      ⟨(layout.legal.edge _).1,(layout.legal.edge _).2,hn⟩)
  constructor
  · rintro (num|(num|num)) _
    · rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
      exact .cons (leg (.inl (num,0))) (.one (leg (.inl (num,1))))
    · rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
      exact .cons (leg (.inr (.inl (num,0)))) (.one (leg (.inr (.inl (num,1)))))
    rw [List.ofFn_succ,List.ofFn_zero]
    have ok := leg (.inr (.inr num))
    rw [waist_eq] at ok
    exact .one ok
  · exact fun idx => live_iff.mp ((number (live ball axis split)).symm idx).property
  · exact fun idx => layout.legal.via _ ((number (live ball axis split)).symm idx).property
  · intro idx
    change 0 < ((schedule ball axis split pick).bill idx).2
    rw [bill]
    generalize ((number (live ball axis split)).symm idx).val = label
    rcases label with arm|(arm|num) <;> norm_num [ticket]
  intro tip one two hit also diff
  have pay := (to_original hit).2
  have pay' := (to_original also).2
  unfold Schedule.inlet at pay pay'
  rw [bill] at pay pay'
  exact layout.corner long ((number (live ball axis split)).symm one.1).property
    ((number (live ball axis split)).symm two.1).property (hit.1.trans also.1.symm) pay pay'
    (fun eq => diff (Prod.ext ((number _).symm.injective (Subtype.ext (congrArg Prod.fst eq)))
      (congrArg (fun pair : Slot × Fin 4 => pair.2) eq)))

theorem Deep.active (deep : Deep ball axis) (layout : Layout ball axis split pick)
    (flags : Slot → Bool) : 0 < (layout.pins flags).size ball := by
  obtain ⟨label,mem,slot,pos,_,inside⟩ := deep.obstruction layout
  let idx := number (live ball axis split) ⟨label,mem⟩
  let plan := revised ball axis split pick flags
  let port : plan.Port := (idx,slot)
  have mass : 0 < (ticket label).2 := by
    rcases label with arm|(arm|num) <;> norm_num [ticket]
  have pos' : value (plan.inlet port) ≠ 0 := by
    change value ((revised ball axis split pick flags).bill idx,slot) ≠ 0
    rw [revised_bill,revise_live]
    simpa only [idx,Equiv.symm_apply_apply] using (show value (ticket label,slot) ≠ 0 from (mul_pos mass pos).ne')
  have land : plan.lands port = pick label slot := by
    change pick ((number (live ball axis split)).symm idx).val slot = _
    simp [idx]
  obtain ⟨dir,insideLeg⟩ : ∃ dir, inner ball (endAt (ends axis split label) dir) (pick label slot) := by
    rcases inside with hi|hi
    · exact ⟨false,hi⟩
    exact ⟨true,Wave.inner_swap hi⟩
  have start : (layout.pins flags).root port dir = endAt (ends axis split label) dir := by
    change endAt (ends axis split ((number (live ball axis split)).symm idx).val) dir = _
    simp [idx]
  exact Fintype.card_pos_iff.mpr ⟨⟨(endAt (ends axis split label) dir,pick label slot),
    mem_filter.mpr ⟨mem_univ _,insideLeg,port,⟨land,pos'⟩,dir,start⟩⟩⟩

namespace Pins
variable {count : ℕ} {points : Fin count → Bool → V} {src dst : V} {tail : List V}
    {labels : List (Option (Fin count))} {batch : Batch V} {plan : Schedule batch} {pins : Pins plan}

omit [Fintype V] in
theorem Tour.frozen (tour : Tour ball points src dst tail labels)
    (act : ∀ idx, inner ball (points idx false) (points idx true)) :
    (src :: (tail ++ [dst])).IsChain (rim ball) ↔ ∀ mark ∈ labels, mark = none := by
  have single {start stop mark} (leg : Leg ball points start stop mark) : rim ball start stop ↔ mark = none := by
    cases mark with
    | none => exact iff_of_true leg rfl
    | some idx =>
      obtain ⟨dir,rfl,rfl⟩ := leg
      refine iff_of_false ?_ (by simp)
      cases dir
      · exact (act idx).2.2
      exact (Wave.inner_swap (act idx)).2.2
  induction tour with
  | one leg => simp [single leg]
  | cons leg _ ih => simp only [List.cons_append,List.isChain_cons_cons,single leg,ih,List.forall_mem_cons]

omit [Fintype V] in
theorem Aligned.frozen (aligned : pins.Aligned ball axis) (nonneg : ∀ path, 0 ≤ batch.w path)
    (act : ∀ idx, inner ball (pins.atEnd idx false) (pins.atEnd idx true))
    (loaded : ∀ idx, 0 < (plan.bill idx).2) : Frozen ball axis batch ↔ plan.n = 0 := by
  constructor
  · intro ice
    by_contra ne
    let idx : Fin plan.n := ⟨0,Nat.pos_of_ne_zero ne⟩
    apply (loaded idx).ne'
    refine sum_eq_zero fun path _ => sum_eq_zero fun num _ => ?_
    rcases (nonneg path).eq_or_lt with zero|pos
    · simp [← zero]
    have stopped := ((aligned path pos).frozen act).mp (ice path pos) _ (List.mem_ofFn.mpr ⟨num,rfl⟩)
    simp [stopped]
  intro empty path pos
  apply ((aligned path pos).frozen act).mpr
  rintro (_|idx) _
  · rfl
  exact (Nat.not_lt_zero _ (lt_of_lt_of_eq idx.isLt empty)).elim

theorem Physical.frozen (physical : pins.Physical ball axis) (nonneg : ∀ path, 0 ≤ batch.w path) :
    Frozen ball axis plan.next ↔ pins.size ball = 0 := by
  obtain ⟨turns,arr⟩ := physical.arrange
  let choices : pins.Choices ball := fun _ _ => axis 0
  exact (arr.aligned nonneg choices).frozen (plan.nonneg nonneg)
    (fun idx => (pins.specification ball idx).1) (physical.nextLoaded turns choices)

end Pins

variable [DecidableEq V]

theorem Layout.front (layout : Layout ball axis split pick) (long : LongConstruction ball)
    (flags : Slot → Bool) : OpenFront ball axis split (revised ball axis split pick flags) :=
  ⟨(layout.physical long flags).paths,layout.fresh long,layout.avoids long,layout.revisedBinary long⟩

end CFMP7.Flow.DoubleStep
