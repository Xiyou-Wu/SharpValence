import Lean_Code.Foundations.Flow.SingleStepFrame

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics Finset Spokes
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V}
  {src dst mid : V} {marks : Fin 7 → V} {pick : I → Fin 4 → V}

omit [Fintype V] [DecidableEq V] in
theorem ring_axis (axis : Edge D src dst) : ringUp D {src,dst} = hub D src dst := by
  ext point
  constructor
  · rintro (mem|⟨left,hl,right,hr,ne,el,er⟩)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
      rcases mem with rfl|rfl
      · exact ⟨.inl rfl,.inr axis.flip⟩
      exact ⟨.inr axis,.inl rfl⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl hr
    rcases hl with rfl|rfl <;> rcases hr with rfl|rfl
    · contradiction
    · exact ⟨.inr el.flip,.inr er.flip⟩
    · exact ⟨.inr er.flip,.inr el.flip⟩
    contradiction
  rintro ⟨he|he,hf|hf⟩
  · exact .inl (by simp [he])
  · exact .inl (by simp [he])
  · exact .inl (by simp [hf])
  exact .inr ⟨src,by simp,dst,by simp,axis.1,he.flip,hf.flip⟩

omit [Fintype V] [DecidableEq V] in
theorem mark_bud (hf : face D src dst mid) : Bud D {src,dst} mid := by
  refine ⟨.inr ⟨src,by simp,dst,by simp,hf.1,(front (edge_symm hf)).flip,(front (turn hf)).flip⟩,?_⟩
  simp [hf.2.1.symm,hf.2.2.1.symm]

structure Start (D : Ball.Complex V) (src dst : V) (marks : Fin 7 → V) (pick : I → Fin 4 → V) : Prop where
  inj : Function.Injective marks
  faces : ∀ idx, face D src dst (marks idx)
  arms : Arms D src dst marks pick
  layout : Layout D src dst marks (activeSpokes D src dst marks) pick

namespace Start
variable (initial : Start D src dst marks pick)

def linePairs (src dst : V) (marks : Fin 7 → V) (active : Finset I) (idx : Fin (Fintype.card ↥active)) :=
  let side := ((number active).symm idx).val
  (root src dst side.2,marks side.1)

include initial in
theorem line (path : Fin 7) :
    Line D (linePairs src dst marks (activeSpokes D src dst marks)) src dst [marks path]
      (List.ofFn (fun slot : Fin 2 => read (activeSpokes D src dst marks) (path,slot))) := by
  let active := activeSpokes D src dst marks
  have agree (side : I) : Agrees D (linePairs src dst marks active) (left src marks side)
      (right dst marks side) (read active side) := by
    by_cases mem : side ∈ active
    · rw [Spokes.read,dif_pos mem,Agrees]
      refine ⟨decide (side.2 ≠ 0),?_⟩
      by_cases he : side.2 = 0 <;> simp [linePairs,endpoint,left,right,root,he]
    rw [Spokes.read,dif_neg mem]
    exact initial.layout.fixed side mem
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  exact .cons (agree (path,0)) (.one (agree (path,1)))

def frontFrame (initial : Start D src dst marks pick) : Frame D {src,dst} src dst (sevenBatch marks) where
  size := Fintype.card ↥(activeSpokes D src dst marks)
  pairs := linePairs src dst marks (activeSpokes D src dst marks)
  read := fun path slot => Spokes.read (activeSpokes D src dst marks) (path,slot)
  spans := by
    intro idx
    let side := ((number (activeSpokes D src dst marks)).symm idx).val
    refine ⟨?_,mark_bud (initial.faces side.1),front (edge_symm (arm_face initial.faces side))⟩
    change root src dst side.2 ∈ ({src,dst} : Set V)
    unfold root; split <;> simp
  active := by
    intro idx
    let side := (number (activeSpokes D src dst marks)).symm idx
    have active := (initial.layout.split side.val side.property).1
    change inner D (root src dst side.val.2) (marks side.val.1)
    unfold left right at active
    unfold root
    split_ifs at active ⊢
    · exact active
    exact inner_swap active
  unique := by
    intro idx key he
    let active := activeSpokes D src dst marks
    have ij (first second : I) (he : (root src dst first.2,marks first.1) =
        (root src dst second.2,marks second.1)) : first = second := by
      refine Prod.ext (initial.inj (congrArg Prod.snd he)) ?_
      have same : root src dst first.2 = root src dst second.2 := congrArg Prod.fst he
      have ne := (initial.faces 0).1
      obtain ⟨_,sideA⟩ := first
      obtain ⟨_,sideB⟩ := second
      fin_cases sideA <;> fin_cases sideB <;> simp [root,ne,ne.symm] at same ⊢
    exact (number active).symm.injective (Subtype.ext (ij _ _ he))
  lines := initial.line
  inside := by
    intro point mem
    rw [seven_support] at mem
    obtain ⟨idx,_,rfl⟩ := mem_image.mp mem
    exact (mark_bud (initial.faces idx)).1

def firstMenu (initial : Start D src dst marks pick) : initial.frontFrame.Menu where
  rows := fun _ => .two .N .N
  pick := (schedule marks (activeSpokes D src dst marks) pick).dst
  openAt := by
    intro idx slot
    let side := (number (activeSpokes D src dst marks)).symm idx
    obtain ⟨hf,ne,out⟩ := outside_mem ((initial.arms _ side.property).2 slot).1
    refine open_iff.mpr ⟨hf,?_⟩
    rw [ring_axis (front (initial.faces 0))]
    intro mem
    have bad : Close D (root dst src side.val.2) (pick side.val slot) := by
      unfold root
      split
      · exact mem.2
      exact mem.1
    exact out (bad.resolve_left ne.symm)

include initial in
theorem firstPlan : initial.firstMenu.plan = schedule marks (activeSpokes D src dst marks) pick := rfl

omit [Fintype V] [DecidableEq V] in
theorem nonneg (marks : Fin 7 → V) : ∀ path, 0 ≤ (sevenBatch marks).w path :=
  fun _ => by change (0:ℝ) ≤ 1/7; norm_num

def second (initial : Start D src dst marks pick) := initial.firstMenu.advance (nonneg marks)

include initial in
theorem secondChoices (hl : LongConstruction D) (q : Qualified D) (idx : Fin initial.second.size) :
    let pair := initial.second.pairs idx
    let ports := openPorts D (ringUp D {src,dst}) pair.1 pair.2
    3 ≤ ports.card ∧ (¬ Fork D (ringUp D {src,dst}) pair.2 → 4 ≤ ports.card) := by
  have strip : Strip D (ringUp D {src,dst}) := by
    rw [ring_axis (front (initial.faces 0))]
    exact hub_strip hl (front (initial.faces 0))
  have span := initial.second.spans idx
  have act := initial.second.active idx
  exact ⟨span.three hl strip q act,span.four hl strip q act⟩

include initial in
theorem secondBinary (hl : LongConstruction D) (menu : initial.second.Menu)
    (prices : menu.PairPrices) (distinct : menu.Distinct) : menu.plan.Binary := by
  apply menu.binary hl _ _ prices distinct
  · rw [ring_axis (front (initial.faces 0))]; exact hub_strip hl (front (initial.faces 0))
  rw [ring_axis (front (initial.faces 0))]; exact hub_bridge (front (initial.faces 0))

end Start

omit [DecidableEq V] in
theorem start_of_seven (hl : LongConstruction D) (q : Qualified D)
    (inj : Function.Injective marks) (faces : ∀ idx, face D src dst (marks idx)) :
    ∃ pick, Start D src dst marks pick := by
  obtain ⟨pick,arms⟩ := arms hl q faces
  exact ⟨_,inj,faces,arms,arms.layout hl inj faces⟩

end
end CFMP7.Flow.Wave
