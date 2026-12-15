import Lean_Code.Foundations.Flow.PanelChartBase

noncomputable section
namespace CFMP7.Flow.SeedPanel
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion DoubleStep ShellRoute
open scoped Classical

variable {V : Type} {ball : Ball.Complex V} {pole across : Axis V} {marks : Marks V}

open Winding.Radii.Count Finset in
theorem Linked.outer_face (linked : Linked ball pole across marks) (frame : Frame ball pole across)
    (star : SeedStar.Double ball (pole 0) (pole 1) (across 0) (across 1))
    (long : LongConstruction ball) (root side : Fin 2) :
    outer ball (pole root) (across side) (marks (nearIndex side)) := by
  obtain ⟨block,mem,both,other⟩ := linked.block frame long side
  have which : pole root ∈ Set.range block := by fin_cases root; exact both.1; exact both.2
  have left := (frame.cross 0 side).1
  have right := (frame.cross 1 side).1
  have tri := linked.faces (nearIndex side)
  have near := (linked.near side).1
  have support : ({pole 0,pole 1,across side,marks (nearIndex side)} : Finset V) = verts block := by
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,vmem]
      exact ⟨both.1,both.2,other⟩
    rw [vcard (ball.simple _ mem)]
    simp [frame.left.1,left,right,tri.2.1,tri.2.2.1,near]
  refine ⟨⟨(frame.cross root side).1,(atRoot tri root).1,near,block,mem,⟨which,other.1⟩,other.2⟩,
    block,⟨mem,⟨which,other.1⟩,other.2⟩,?_⟩
  rintro test ⟨ht,⟨_,ac⟩,mark⟩
  have axis := star.only tri (linked.away _ 0) (linked.away _ 1) ht mark
  apply SeedStar.same_block mem ht
  intro vertex hv
  have inside := vmem.mpr hv
  rw [← support] at inside
  simp only [mem_insert,mem_singleton] at inside
  rcases inside with rfl|rfl|rfl|rfl
  · exact axis.1
  · exact axis.2
  · exact ac
  exact mark

def belt (idx : Fin 4) : Slot := .inr (.inr idx)

def flank (idx : Fin 4) (flag : Bool) : Slot :=
  if flag then .inr (.inl (nearIndex (pair idx).1,(pair idx).2))
  else .inl (nearIndex (pair idx).2,(pair idx).1)

def corner (split : Split V) (idx : Fin 4) (flag : Bool) :=
  if flag then split.y (nearIndex (pair idx).1) else split.x (nearIndex (pair idx).2)

def opposite (mark : Fin 5) : Fin 2 := if mark = 0 then 0 else 1

theorem opposite_near (side : Fin 2) : opposite (nearIndex side) = side := by fin_cases side <;> rfl

def aim (axis : Tet V) (split : Split V) : Slot → V
  | .inl arm => rhs axis (opposite arm.1)
  | .inr (.inl arm) => lhs axis (opposite arm.1)
  | .inr (.inr idx) => corner split idx false

theorem flank_ne (idx : Fin 4) (flag : Bool) : flank idx flag ≠ belt idx := by
  cases flag <;> simp [flank,belt]

attribute [local instance] Stage.finite Stage.live
namespace Start
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {src aux later : Stage Q}
  {home : src.Cell} {which : Pair} {base : aux.Cell} {axis : Tet aux.V}
  {split : Split aux.V} {initial : Split src.V}
  (init : Start src home which aux base axis split initial) (step : Stage.Rise aux later)

include init in
theorem belt_outer (idx : Fin 4) (flag : Bool) :
    outer aux.ball (lhs axis (pair idx).1) (rhs axis (pair idx).2) (corner split idx flag) := by
  cases flag
  · exact init.seed.first.outer_face init.seed.frame init.star aux.long _ _
  have tri := init.seed.second.outer_face init.seed.frame.rev init.star.swap aux.long
    (pair idx).2 (pair idx).1
  exact Roof.outer_reorder tri (Set.insert_comm ..) tri.1.1.symm tri.1.2.2.1 tri.1.2.1

include init in
theorem flank_outer (idx : Fin 4) (flag : Bool) :
    outer aux.ball (blue axis split (flank idx flag)) (red axis split (flank idx flag))
      (aim axis split (flank idx flag)) := by
  have tri := init.belt_outer idx flag
  cases flag
  · simp only [flank,Bool.false_eq_true,if_false,blue,red,aim,opposite_near]
    exact Roof.outer_reorder tri (by rw [Set.pair_comm]; rfl) tri.1.2.1 tri.1.1 tri.1.2.2.1.symm
  simp only [flank,if_true,blue,red,aim,opposite_near]
  exact Roof.outer_reorder tri (by ext; simp [corner]; tauto) tri.1.2.2.1.symm tri.1.2.1.symm tri.1.1.symm

def triangle (label : Slot) (vertex : aux.V) : Set later.V :=
  {step.inc (blue axis split label),step.inc (red axis split label),step.inc vertex}

theorem locate (label : Slot) (vertex : aux.V)
    (tri : outer aux.ball (blue axis split label) (red axis split label) vertex) :
    ∃ flag, step.layer.r.base (init.side step label flag) =
      triangle (axis:=axis) (split:=split) step label vertex := by
  have lifted := outer_embed step.inc tri
  have aligned : outer (enlarge step.inc aux.ball) (step.layer.a (init.site label))
      (step.layer.b (init.site label)) (step.inc vertex) ∧
      ({step.layer.a (init.site label),step.layer.b (init.site label),step.inc vertex} : Set later.V) =
        triangle (axis:=axis) (split:=split) step label vertex := by
    rw [step.left,step.right,triangle]
    rcases init.colored label with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [← ha,← hb]; exact ⟨lifted,rfl⟩
    rw [← ha,← hb]
    exact ⟨Roof.outer_reorder lifted (Set.insert_comm ..) lifted.1.1.symm lifted.1.2.2.1 lifted.1.2.1,
      Set.insert_comm ..⟩
  rw [← aligned.2]
  rcases (step.layer.p (init.site label)).ends aligned.1 with eq|eq
  · exact ⟨true,by rw [eq]; exact step.layer.left _⟩
  exact ⟨false,by rw [eq]; exact step.layer.right _⟩

def turn (label : Slot) : Bool := decide (step.layer.r.base (init.side step label true) =
  triangle (axis:=axis) (split:=split) step label (aim axis split label))

def wall (label : Slot) (flag : Bool) := init.side step label (flag ^^ init.turn step label)

theorem facing (label : Slot)
    (tri : outer aux.ball (blue axis split label) (red axis split label) (aim axis split label)) :
    step.layer.r.base (init.wall step label false) =
      triangle (axis:=axis) (split:=split) step label (aim axis split label) := by
  obtain ⟨flag,eq⟩ := init.locate step label _ tri
  simp only [wall,Bool.false_xor,turn]
  by_cases hit : step.layer.r.base (init.side step label true) =
      triangle (axis:=axis) (split:=split) step label (aim axis split label)
  · rwa [decide_eq_true hit]
  rw [decide_eq_false hit]
  cases flag
  · exact eq
  exact (hit eq).elim

theorem wall_inj (label : Slot) : Function.Injective (init.wall step label) := by
  intro one two he
  have eq := step.side_injective _ he
  simpa using congrArg (fun flag => flag ^^ init.turn step label) eq

theorem wall_pair {one two test : Slot} {left right flag : Bool} (ne : one ≠ two)
    (hit : init.wall step one left = init.wall step two right)
    (also : init.wall step one left = init.wall step test flag) : test = one ∨ test = two :=
  init.side_pair step ne hit also

theorem belt_base (idx : Fin 4) (flag : Bool) :
    step.layer.r.base (init.wall step (belt idx) flag) =
      {step.inc (lhs axis (pair idx).1),step.inc (rhs axis (pair idx).2),step.inc (corner split idx flag)} := by
  have front := init.facing step (belt idx) (init.belt_outer idx false)
  cases flag
  · exact front
  have tri := init.belt_outer idx true
  obtain ⟨choice,eq⟩ := init.locate step (belt idx) _ tri
  have diff : choice ≠ init.turn step (belt idx) := by
    intro same
    simp only [wall,Bool.false_xor,← same,eq] at front
    have mem : step.inc (corner split idx true) ∈
        ({step.inc (lhs axis (pair idx).1),step.inc (rhs axis (pair idx).2),
          step.inc (corner split idx false)} : Set later.V) := by
      change step.inc (corner split idx true) ∈ triangle (axis:=axis) (split:=split) step
        (belt idx) (aim axis split (belt idx))
      rw [← front]
      simp [triangle]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,EmbeddingLike.apply_eq_iff_eq] at mem
    exact init.seed.apart init.star (flank idx true) (flank idx false)
      ((mem.resolve_left tri.1.2.1.symm).resolve_left tri.1.2.2.1.symm)
  have flip : (true ^^ init.turn step (belt idx)) = choice := by
    revert diff
    generalize init.turn step (belt idx) = twist
    cases twist <;> cases choice <;> simp
  rw [wall,flip]
  exact eq

theorem shared_wall (idx : Fin 4) (flag : Bool) :
    init.wall step (flank idx flag) false = init.wall step (belt idx) flag := by
  apply step.layer.r.once
  change step.layer.r.base _ ⊆ step.layer.r.base _
  rw [init.facing step _ (init.flank_outer idx flag),init.belt_base]
  cases flag <;> simp [triangle,flank,blue,red,aim,corner,opposite_near,Set.insert_subset_iff]

theorem flank_base (idx : Fin 4) (flag : Bool) :
    step.layer.r.base (init.wall step (flank idx flag) false) =
      {step.inc (lhs axis (pair idx).1),step.inc (rhs axis (pair idx).2),step.inc (corner split idx flag)} := by
  rw [init.shared_wall,init.belt_base]

theorem belt_iff {idx : Fin 4} {flag choice : Bool} {other : Slot} (ne : other ≠ belt idx) :
    init.wall step (belt idx) flag = init.wall step other choice ↔ other = flank idx flag ∧ choice = false := by
  constructor
  · intro hit
    have eq := (init.wall_pair step (flank_ne idx flag).symm (init.shared_wall step idx flag).symm hit).resolve_left ne
    subst other
    exact ⟨rfl,init.wall_inj step _ (hit.symm.trans (init.shared_wall step idx flag).symm)⟩
  rintro ⟨rfl,rfl⟩
  exact (init.shared_wall step idx flag).symm

theorem flank_iff {idx : Fin 4} {flag choice : Bool} {other : Slot} (ne : other ≠ flank idx flag) :
    init.wall step (flank idx flag) false = init.wall step other choice ↔ other = belt idx ∧ choice = flag := by
  rw [init.shared_wall]
  constructor
  · intro hit
    have eq := (init.wall_pair step (flank_ne idx flag).symm (init.shared_wall step idx flag).symm hit).resolve_right ne
    subst other
    exact ⟨rfl,init.wall_inj step _ hit.symm⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem flank_back (idx : Fin 4) (flag : Bool) (num : Fin 4) (choice : Bool) :
    init.wall step (flank idx flag) true ≠ init.wall step (belt num) choice := by
  intro hit
  have ne : flank idx flag ≠ belt num := by cases flag <;> simp [flank,belt]
  exact (by decide : true ≠ false) ((init.belt_iff step ne).mp hit.symm).2

theorem on_wall (label : Slot) (face : F aux.ball) :
    (∃ flag, init.wall step label flag = face) ↔
      step.inc (blue axis split label) ∈ step.layer.r.base face ∧
      step.inc (red axis split label) ∈ step.layer.r.base face := by
  constructor
  · rintro ⟨flag,rfl⟩
    exact init.touches step _ _
  intro hit
  have ends : step.layer.a (init.site label) ∈ step.layer.r.base face ∧
      step.layer.b (init.site label) ∈ step.layer.r.base face := by
    rw [step.left,step.right]
    rcases init.colored label with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [← ha,← hb]
    · exact hit
    exact hit.symm
  have path := step.layer.p (init.site label)
  obtain ⟨vertex,tri,eq⟩ := step.layer.r.other path.left.1.1 ends.1 ends.2
  suffices ∃ flag, init.side step label flag = face by
    obtain ⟨flag,he⟩ := this
    exact ⟨flag ^^ init.turn step label,by simp [wall,he]⟩
  rcases path.ends tri with rfl|rfl
  · exact ⟨true,step.layer.r.once _ _ ((step.layer.left _).trans eq.symm).subset⟩
  exact ⟨false,step.layer.r.once _ _ ((step.layer.right _).trans eq.symm).subset⟩

theorem flank_direction (idx : Fin 4) (flag choice : Bool) :
    step.inc (aim axis split (flank idx flag)) ∈ step.layer.r.base (init.wall step (flank idx flag) choice) ↔
      choice = false := by
  constructor
  · intro mem
    have both := init.touches step (flank idx flag) (choice ^^ init.turn step (flank idx flag))
    have through : ∃ side, init.wall step (belt idx) side = init.wall step (flank idx flag) choice := by
      apply (init.on_wall step _ _).mpr
      cases flag <;> simp only [flank,if_true,Bool.false_eq_true,if_false,aim,opposite_near] at mem
      · exact ⟨both.1,mem⟩
      exact ⟨mem,both.2⟩
    obtain ⟨side,hit⟩ := through
    exact ((init.belt_iff step (flank_ne idx flag)).mp hit).2
  rintro rfl
  rw [init.facing step _ (init.flank_outer idx flag)]
  simp [triangle]

end Start
end CFMP7.Flow.SeedPanel
