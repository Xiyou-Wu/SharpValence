import Lean_Code.Proofs.Quant.Spoke

/-! Parameterization of the CFMP7 single-star construction by the actual
number of incident tetrahedra. Only the seed is degree dependent.
All subsequent extensions use the existing policy and proofs. -/
noncomputable section
namespace CFMPA.Quant.Star
open CFMP7 CFMP7.Flow CFMP7.Ball Finset
variable {n : ℕ}

open Curvature Combinatorics Wave
open scoped Classical
section
variable {V : Type} [Fintype V] {D : Ball.Complex V} {x y : V}
  {a : Fin n → V} {d : (Spoke n) → Fin 4 → V} {i j : (Spoke n)} {k l : Fin 4}

def activeSpokes (D : Ball.Complex V) (x y : V) (a : Fin n → V) :=
  univ.filter (fun i : (Spoke n) => inner D (left x a i) (right y a i))

def Arms (D : Ball.Complex V) (x y : V) (a : Fin n → V) (d : (Spoke n) → Fin 4 → V) :=
  ∀ i ∈ activeSpokes D x y a,
    Options D (root x y i.2) (root y x i.2) (a i.1) (d i)

omit [Fintype V] in
theorem arm_face (fa : ∀ i, face D x y (a i)) (i : (Spoke n)) :
    face D (root x y i.2) (root y x i.2) (a i.1) := by
  unfold root; split
  · exact fa _
  exact swap (fa _)

omit [Fintype V] in
theorem arm_edge (fa : ∀ i, face D x y (a i)) (i : (Spoke n)) :
    Edge D (left x a i) (right y a i) := by
  unfold left right; split
  · exact front (edge_symm (fa _))
  exact (front (turn (fa _))).flip

theorem Arms.same (hd : Arms D x y a d) (hi : i ∈ activeSpokes D x y a)
    (hj : j ∈ activeSpokes D x y a) (he : d i k = d j l) : i.2 = j.2 := by
  have h1 := ((hd i hi).2 k).1
  have h2 := ((hd j hj).2 l).1
  rw [← he] at h2
  by_contra hn
  have h3 : root x y j.2 = root y x i.2 ∧ root y x j.2 = root x y i.2 := by
    unfold root; split_ifs <;> first | exact ⟨rfl,rfl⟩ | omega
  rw [h3.1,h3.2] at h2
  exact separate h1 h2

theorem Arms.layout (hd : Arms D x y a d) (hl : LongConstruction D)
    (inj : Function.Injective a) (fa : ∀ i, face D x y (a i)) :
    Layout D x y a (activeSpokes D x y a) d := by
  constructor
  · intro i hi
    have e := arm_edge fa i
    by_contra hn
    exact hi (mem_filter.mpr ⟨mem_univ _,e.1,e.2,hn⟩)
  · intro i hi
    refine ⟨(mem_filter.mp hi).2,?_⟩
    intro k
    have hh := (outside_mem ((hd i hi).2 k).1).1
    unfold left right; unfold root at hh
    split_ifs at hh ⊢
    · exact hh
    exact swap hh
  · intro i hi k j he
    have hh := (outside_mem ((hd i hi).2 k).1).2.2
    rw [he] at hh
    unfold root at hh
    split at hh
    · exact hh (front (turn (fa _)))
    exact hh (front (edge_symm (fa _)))
  intro i hi j hj k l ne he
  have eq := hd.same hi hj he
  have hne : a i.1 ≠ a j.1 := by
    intro ha
    have e := Prod.ext (inj ha) eq
    subst j
    exact ne (Prod.ext rfl ((hd i hi).1 he))
  have h1 := ((hd i hi).2 k).1
  have h2 := ((hd j hj).2 l).1
  have fj := arm_face fa j
  rw [← he,← eq] at h2
  rw [← eq] at fj
  refine ⟨((hd i hi).2 k).2 (competitor hl (arm_face fa i) fj h1 h2 hne).2,?_⟩
  intro u hu m hm
  have eu := hd.same hu hi hm
  have h3 := ((hd u hu).2 m).1
  have fu := arm_face fa u
  rw [hm,eu] at h3
  rw [eu] at fu
  rcases at_most_two hl (arm_face fa i) fj fu h1 h2 h3 hne with e|e
  · have eq' := Prod.ext (inj e) eu
    subst u
    exact .inl (Prod.ext rfl ((hd i hi).1 hm))
  have eq' := Prod.ext (inj e) (eu.trans eq)
  subst u
  exact .inr (Prod.ext rfl ((hd j hj).1 (hm.trans he)))


end

variable [NeZero n]
variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V}
  {src dst mid : V} {marks : Fin n → V} {pick : (Spoke n) → Fin 4 → V}
structure Start (D : Ball.Complex V) (src dst : V) (marks : Fin n → V) (pick : (Spoke n) → Fin 4 → V) : Prop where
  inj : Function.Injective marks
  faces : ∀ idx, face D src dst (marks idx)
  arms : Arms D src dst marks pick
  layout : Layout D src dst marks (activeSpokes D src dst marks) pick

namespace Start
variable (initial : Start D src dst marks pick)

def linePairs (src dst : V) (marks : Fin n → V) (active : Finset (Spoke n)) (idx : Fin (Fintype.card ↥active)) :=
  let side := ((number active).symm idx).val
  (root src dst side.2,marks side.1)

include initial in
omit [NeZero n] [DecidableEq V] in
theorem line (path : Fin n) :
    Line D (linePairs src dst marks (activeSpokes D src dst marks)) src dst [marks path]
      (List.ofFn (fun slot : Fin 2 => read (activeSpokes D src dst marks) (path,slot))) := by
  let active := activeSpokes D src dst marks
  have agree (side : (Spoke n)) : Agrees D (linePairs src dst marks active) (left src marks side)
      (right dst marks side) (read active side) := by
    by_cases mem : side ∈ active
    · rw [read,dif_pos mem,Agrees]
      refine ⟨decide (side.2 ≠ 0),?_⟩
      by_cases he : side.2 = 0 <;> simp [linePairs,endpoint,left,right,root,he]
    rw [read,dif_neg mem]
    exact initial.layout.fixed side mem
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  exact .cons (agree (path,0)) (.one (agree (path,1)))

def frontFrame (initial : Start D src dst marks pick) : Frame D {src,dst} src dst (seedBatch marks) where
  size := Fintype.card ↥(activeSpokes D src dst marks)
  pairs := linePairs src dst marks (activeSpokes D src dst marks)
  read := fun path slot => read (activeSpokes D src dst marks) (path,slot)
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
    have ij (first second : (Spoke n)) (he : (root src dst first.2,marks first.1) =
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
    rw [seed_support] at mem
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

theorem full (port : initial.firstMenu.plan.Port) : value (initial.firstMenu.plan.inlet port) ≠ 0 := by
  change value (((schedule marks (activeSpokes D src dst marks) pick).bill port.1),port.2) ≠ 0
  rw [bill]
  have ratePos := (rate_bounds (.two .N .N)).1
  apply mul_ne_zero (by simp [NeZero.ne n] : (1:ℝ)/(n:ℝ) ≠ 0)
  refine mul_ne_zero ratePos.ne' (inv_ne_zero ?_)
  generalize port.2 = pos
  fin_cases pos <;> norm_num [cost,Flow.D,ratio]

theorem separate : initial.firstMenu.Distinct := by
  intro tip one two ha hb eq
  refine Prod.ext eq ?_
  let idx := (number (activeSpokes D src dst marks)).symm one.1
  have he : pick idx.val one.2 = pick ((number (activeSpokes D src dst marks)).symm two.1).val two.2 :=
    ha.1.trans hb.1.symm
  rw [← eq] at he
  exact (initial.arms _ idx.property).1 he


end Start
namespace Start
variable {ball : Ball.Complex V} {marks : Fin n → V} {pick : (Spoke n) → Fin 4 → V}
    (initial : Start ball src dst marks pick)

def pins : DoubleStep.Pins initial.firstMenu.plan where
  atEnd := fun idx => endpoint (initial.frontFrame.pairs idx)
  distinct := fun idx => (initial.frontFrame.active idx).1
  hint := fun _ _ => none

theorem crossed : initial.pins.Crossed := by
  intro tip first second hit also diff
  have common := Frame.Menu.common (menu:=initial.firstMenu) hit also
  exact ⟨false,false,common,fun eq => diff (initial.separate tip first second hit also
    (initial.frontFrame.unique (Prod.ext common eq)))⟩

theorem physical : SinglePins.Physical ball src dst initial.pins := by
  refine ⟨fun path _ => (initial.frontFrame.lines path).tour,initial.frontFrame.active,
    fun idx slot => (open_iff.mp (initial.firstMenu.openAt idx slot)).1,?_,initial.crossed,
    initial.layout.binary,initial.firstMenu.fresh,?_⟩
  · intro idx
    change 0 < ((schedule marks (activeSpokes ball src dst marks) pick).bill idx).2
    rw [bill]
    simp [NeZero.pos n]
  intro idx slot
  have outside := (open_iff.mp (initial.firstMenu.openAt idx slot)).2
  exact ⟨fun eq => outside (.inl (by simp [show initial.firstMenu.pick idx slot = src from eq])),
    fun eq => outside (.inl (by simp [show initial.firstMenu.pick idx slot = dst from eq]))⟩


end Start
end CFMPA.Quant.Star
