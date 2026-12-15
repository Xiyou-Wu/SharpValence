import Lean_Code.Foundations.Flow.DoubleNextSlots

noncomputable section
namespace CFMP7.Flow.DoubleStep.Pins
open Ball Curvature Schedule.Successors Finset
open scoped Classical

variable {V : Type} {ball : Ball.Complex V} {batch : Batch V} {plan : Schedule batch}
  {pins : Pins plan} {axis : Tet V} {count : ℕ} {ends : Fin count → Bool → V}
  {src dst mid : V}

def Leg (ball : Ball.Complex V) (ends : Fin count → Bool → V) (src dst : V) : Option (Fin count) → Prop
  | none => rim ball src dst
  | some idx => ∃ dir, src = ends idx dir ∧ dst = ends idx (!dir)

inductive Tour (ball : Ball.Complex V) (ends : Fin count → Bool → V) :
    V → V → List V → List (Option (Fin count)) → Prop
  | one {src dst mark} (leg : Leg ball ends src dst mark) : Tour ball ends src dst [] [mark]
  | cons {src dst mid mark tail marks} (leg : Leg ball ends src mid mark)
      (rest : Tour ball ends mid dst tail marks) : Tour ball ends src dst (mid::tail) (mark::marks)

theorem Leg.reverse {mark} (leg : Leg ball ends src dst mark) : Leg ball ends dst src mark := by
  cases mark with
  | none =>
    obtain ⟨third,outer'⟩ := leg
    refine ⟨third,?_⟩
    simp only [outer,face,contains,and_assoc,and_comm,and_left_comm,ne_comm] at outer' ⊢
    exact outer'
  | some idx =>
    obtain ⟨dir,rfl,rfl⟩ := leg
    exact ⟨!dir,rfl,by simp⟩

theorem Tour.append {left right ids tags} (front : Tour ball ends src mid left ids)
    (tail : Tour ball ends mid dst right tags) :
    Tour ball ends src dst (left ++ mid::right) (ids ++ tags) := by
  induction front with
  | one leg => exact .cons leg tail
  | cons leg _ ih => exact .cons leg (ih tail)

theorem Tour.chain {choices : Fin count → Fin 4 → V} {tail labels}
    (active : ∀ idx, inner ball (ends idx false) (ends idx true))
    (via : ∀ idx slot, face ball (ends idx false) (ends idx true) (choices idx slot))
    (tour : Tour ball ends src dst tail labels) : Chain ball choices src dst tail labels := by
  have good {start stop mark} (leg : Leg ball ends start stop mark) :
      Schedule.Successors.Good ball choices start stop mark := by
    cases mark with
    | none => exact leg
    | some idx =>
      obtain ⟨dir,rfl,rfl⟩ := leg
      cases dir
      · exact ⟨active idx,via idx⟩
      exact ⟨Wave.inner_swap (active idx),fun slot => swap (via idx slot)⟩
  induction tour with
  | one leg => exact .one (good leg)
  | cons leg _ ih => exact .cons (good leg) ih

def Aligned (pins : Pins plan) (ball : Ball.Complex V) (axis : Tet V) :=
  ∀ path, 0 < batch.w path → Tour ball pins.atEnd (Ball.ends axis (batch.tag path)).1
    (Ball.ends axis (batch.tag path)).2 (batch.mid path) (List.ofFn (plan.read path))

structure Physical (pins : Pins plan) (ball : Ball.Complex V) (axis : Tet V) : Prop where
  aligned : pins.Aligned ball axis
  active : ∀ idx, inner ball (pins.atEnd idx false) (pins.atEnd idx true)
  triangles : ∀ idx slot, face ball (pins.atEnd idx false) (pins.atEnd idx true) (plan.dst idx slot)
  loaded : ∀ idx, 0 < (plan.bill idx).2
  crossed : pins.Crossed

theorem Physical.paths (physical : pins.Physical ball axis) : readsAt ball axis plan :=
  fun path pos => ((physical.aligned path pos).chain physical.active physical.triangles).along

def Place (ball : Ball.Complex V) (ends : Fin count → Bool → V) (dst : V) :
    (src : V) → (tail : List V) → (Fin (tail.length+1) → Gap V) →
      (Fin (tail.length+1) → Fin 4 → List (Option (Fin count))) → Prop
  | src, [], gaps, tags => ∀ slot, 0 < (gaps 0).share slot →
      Tour ball ends src dst ((gaps 0).insert slot) (tags 0 slot)
  | src, mid::tail, gaps, tags =>
      (∀ slot, 0 < (gaps 0).share slot → Tour ball ends src mid ((gaps 0).insert slot) (tags 0 slot)) ∧
      Place ball ends dst mid tail (fun pos => gaps pos.succ) (fun pos => tags pos.succ)

variable {tail : List V} {gaps : Fin (tail.length+1) → Gap V}
  {tags : Fin (tail.length+1) → Fin 4 → List (Option (Fin count))}

theorem Place.ready {choices : Fin count → Fin 4 → V} (place : Place ball ends dst src tail gaps tags)
    (active : ∀ idx, inner ball (ends idx false) (ends idx true))
    (via : ∀ idx slot, face ball (ends idx false) (ends idx true) (choices idx slot)) :
    Ready ball choices dst src tail gaps tags := by
  induction tail generalizing src with
  | nil =>
    rw [Place] at place
    rw [Ready]
    exact fun slot pos => (place slot pos).chain active via
  | cons mid tail ih =>
    rw [Place] at place
    rw [Ready]
    exact ⟨fun slot pos => (place.1 slot pos).chain active via,ih place.2⟩

theorem Place.travel (place : Place ball ends dst src tail gaps tags)
    (pick : Fin (tail.length+1) → Fin 4) (pos : ∀ idx, 0 < (gaps idx).share (pick idx)) :
    Tour ball ends src dst (insertAtGaps tail fun idx => (gaps idx).insert (pick idx))
      (List.ofFn fun idx => tags idx (pick idx)).flatten := by
  induction tail generalizing src with
  | nil =>
    rw [Place] at place
    simpa [insertAtGaps,List.ofFn_succ] using place _ (pos 0)
  | cons mid tail ih =>
    rw [Place] at place
    rw [insertAtGaps,List.ofFn_succ,List.flatten_cons]
    exact (place.1 _ (pos 0)).append (ih place.2 (fun idx => pick idx.succ) (fun idx => pos idx.succ))

variable [Fintype V]

def pieceAt (plan : Schedule batch) : Option (Fin plan.n) → Gap V
  | none => .frozen
  | some idx => .split (plan.row idx) (plan.dst idx)

def labelsAt (pins : Pins plan) (ball : Ball.Complex V) (dir : Bool) (slot : Fin 4) :
    Option (Fin plan.n) → List (Option (Fin (pins.size ball)))
  | none => [none]
  | some idx => [pins.label ball (idx,slot) dir,pins.label ball (idx,slot) (!dir)]

theorem Physical.leg (physical : pins.Physical ball axis) (idx slot dir)
    (pos : 0 < fraction (plan.row idx) slot) :
    Leg ball (pins.keyEnd ball) (pins.atEnd idx dir) (plan.dst idx slot) (pins.label ball (idx,slot) dir) := by
  have hit : plan.hits (plan.dst idx slot) (idx,slot) := ⟨rfl,(mul_pos (physical.loaded idx) pos).ne'⟩
  cases eq : pins.label ball (idx,slot) dir with
  | some num =>
    have same := ((pins.label_iff ball _ _ _).mp eq).2
    exact ⟨false,congrArg Prod.fst same,congrArg Prod.snd same⟩
  | none =>
    have adj : Adj ball (pins.atEnd idx dir) (plan.dst idx slot) := by
      cases dir
      · exact Wave.front (edge_symm (physical.triangles idx slot))
      exact Wave.front (Wave.turn (physical.triangles idx slot))
    change rim ball _ _
    by_contra notRim
    have mem : (pins.root (idx,slot) dir,plan.lands (idx,slot)) ∈ pins.activePairs ball :=
      mem_filter.mpr ⟨mem_univ _,⟨adj.1,adj.2,notRim⟩,(idx,slot),hit,dir,rfl⟩
    rw [label,dif_pos mem,if_pos hit.2] at eq
    contradiction

theorem Physical.step (physical : pins.Physical ball axis) {mark : Option (Fin plan.n)}
    (leg : Leg ball pins.atEnd src dst mark) :
    ∃ dir, ∀ slot, 0 < (pieceAt plan mark).share slot → Tour ball (pins.keyEnd ball) src dst
      ((pieceAt plan mark).insert slot) (pins.labelsAt ball dir slot mark) := by
  cases mark with
  | none => exact ⟨false,fun _ _ => .one leg⟩
  | some idx =>
    obtain ⟨dir,rfl,rfl⟩ := leg
    exact ⟨dir,fun slot pos => .cons (physical.leg idx slot dir pos)
      (.one (physical.leg idx slot (!dir) pos).reverse)⟩

theorem Physical.place (physical : pins.Physical ball axis)
    {ids : Fin (tail.length+1) → Option (Fin plan.n)} (tour : Tour ball pins.atEnd src dst tail (List.ofFn ids)) :
    ∃ flip : Fin (tail.length+1) → Bool, Place ball (pins.keyEnd ball) dst src tail
      (fun idx => pieceAt plan (ids idx)) (fun idx slot => pins.labelsAt ball (flip idx) slot (ids idx)) := by
  induction tail generalizing src with
  | nil =>
    rw [List.ofFn_succ,List.ofFn_zero] at tour
    cases tour with
    | one leg =>
      obtain ⟨dir,ok⟩ := physical.step leg
      exact ⟨fun _ => dir,by rw [Place]; exact ok⟩
  | cons mid tail ih =>
    rw [List.ofFn_succ] at tour
    cases tour with
    | cons leg rest =>
      obtain ⟨dir,ok⟩ := physical.step leg
      obtain ⟨flip,later⟩ := ih rest
      refine ⟨Fin.cons dir flip,?_⟩
      rw [Place]
      simpa only [Fin.cons_zero,Fin.cons_succ] using And.intro ok later

def Arranged (pins : Pins plan) (ball : Ball.Complex V) (axis : Tet V) (turns : Turns batch) :=
  ∀ path, 0 < batch.w path → Place ball (pins.keyEnd ball) (Ball.ends axis (batch.tag path)).2
    (Ball.ends axis (batch.tag path)).1 (batch.mid path) (plan.plan path) ((pins.branch ball turns).word path)

theorem Physical.arrange (physical : pins.Physical ball axis) : ∃ turns, pins.Arranged ball axis turns := by
  have aux (path) : ∃ flip : Fin ((batch.mid path).length+1) → Bool, 0 < batch.w path →
      Place ball (pins.keyEnd ball) (Ball.ends axis (batch.tag path)).2 (Ball.ends axis (batch.tag path)).1
        (batch.mid path) (fun idx => pieceAt plan (plan.read path idx))
        (fun idx slot => pins.labelsAt ball (flip idx) slot (plan.read path idx)) := by
    by_cases pos : 0 < batch.w path
    · obtain ⟨flip,ok⟩ := physical.place (physical.aligned path pos)
      exact ⟨flip,fun _ => ok⟩
    exact ⟨fun _ => false,fun hp => (pos hp).elim⟩
  choose turns ok using aux
  refine ⟨turns,fun path pos => ?_⟩
  have gaps : plan.plan path = fun idx => pieceAt plan (plan.read path idx) := by
    funext idx
    unfold Schedule.plan sharedPlan
    cases plan.read path idx <;> rfl
  have words : (pins.branch ball turns).word path =
      fun idx slot => pins.labelsAt ball (turns path idx) slot (plan.read path idx) := by
    funext idx slot
    unfold word
    cases plan.read path idx <;> rfl
  rw [gaps,words]
  exact ok path pos

end CFMP7.Flow.DoubleStep.Pins
