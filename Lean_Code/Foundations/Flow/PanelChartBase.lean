import Lean_Code.Foundations.Flow.SeedPanel
import Lean_Code.Foundations.Flow.RiseDisplay

noncomputable section
namespace CFMP7.Flow.SeedPanel
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion DoubleStep ShellRoute
open scoped Classical

variable {V : Type} {ball : Ball.Complex V} {axis : Tet V} {split : Split V}

def blue (axis : Tet V) (split : Split V) : Slot → V
  | .inl arm => lhs axis arm.2
  | .inr (.inl arm) => split.y arm.1
  | .inr (.inr idx) => lhs axis (pair idx).1

def red (axis : Tet V) (split : Split V) : Slot → V
  | .inl arm => split.x arm.1
  | .inr (.inl arm) => rhs axis arm.2
  | .inr (.inr idx) => rhs axis (pair idx).2

theorem colors (axis : Tet V) (split : Split V) (label : Slot) :
    let edge := DoubleStep.ends axis split label
    (blue axis split label = edge.1 ∧ red axis split label = edge.2) ∨
    (blue axis split label = edge.2 ∧ red axis split label = edge.1) := by
  rcases label with ⟨idx,side⟩ | (⟨idx,side⟩ | idx)
  · fin_cases side <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
  · fin_cases side <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨rfl,rfl⟩

theorem Selected.apart (chosen : Selected ball axis split) (star : Stars ball axis)
    (one two : Slot) : blue axis split one ≠ red axis split two := by
  have cross (first second) : split.y first ≠ split.x second := by
    intro he
    have face := chosen.second.faces first
    rw [he] at face
    exact star.separate _ (chosen.first.faces second) face
  rcases one with arm | (arm | idx) <;> rcases two with other | (other | num) <;>
    first | exact (atRoot (chosen.first.faces _) _).1 | exact (chosen.frame.cross _ _).1
          | exact (atRoot (chosen.second.faces _) _).1.symm | exact cross _ _

theorem Selected.identify (chosen : Selected ball axis split) {one two : Slot}
    (left : blue axis split one = blue axis split two)
    (right : red axis split one = red axis split two) : one = two := by
  have inj {pole : Axis V} (ne : pole 0 ≠ pole 1) : Function.Injective pole := by
    intro first second same
    fin_cases first <;> fin_cases second <;> first | rfl | exact (ne same).elim | exact (ne same.symm).elim
  have first := inj (pole:=lhs axis) chosen.frame.left.1
  have second := inj (pole:=rhs axis) chosen.frame.right.1
  rcases one with arm | (arm | idx) <;> rcases two with other | (other | num)
  · exact congrArg Sum.inl (Prod.ext (chosen.first.inj right) (first left))
  · exact (chosen.second.away _ _ left.symm).elim
  · exact (chosen.first.away _ _ right).elim
  · exact (chosen.second.away _ _ left).elim
  · exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (chosen.second.inj left) (second right))
  · exact (chosen.second.away _ _ left).elim
  · exact (chosen.first.away _ _ right.symm).elim
  · exact (chosen.second.away _ _ left.symm).elim
  exact congrArg (Sum.inr ∘ Sum.inr) (pair_inj (Prod.ext (first left) (second right)))

theorem three_only {first second third left right top bottom : V}
    (ha : left ∈ ({first,second,third} : Set V)) (hb : right ∈ ({first,second,third} : Set V))
    (hc : top ∈ ({first,second,third} : Set V)) (hd : bottom ∈ ({first,second,third} : Set V))
    (ac : left ≠ top) (ad : left ≠ bottom) (bc : right ≠ top) (bd : right ≠ bottom) :
    left = right ∨ top = bottom := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at *
  grind

attribute [local instance] Stage.finite Stage.live
namespace Start
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {src aux later : Stage Q}
  {home : src.Cell} {which : Pair} {base : aux.Cell} {axis : Tet aux.V}
  {split : Split aux.V} {initial : Split src.V}
  (init : Start src home which aux base axis split initial) (step : Stage.Rise aux later)

def site (label : Slot) : I aux.ball := edgeIndex (init.front label).1

theorem site_order (label : Slot) :
    let edge := DoubleStep.ends axis split label
    (edge.1 = A (init.site label) ∧ edge.2 = Expansion.B (init.site label)) ∨
    (edge.1 = Expansion.B (init.site label) ∧ edge.2 = A (init.site label)) :=
  cover (init.front label).1

theorem colored (label : Slot) :
    (blue axis split label = A (init.site label) ∧ red axis split label = Expansion.B (init.site label)) ∨
    (blue axis split label = Expansion.B (init.site label) ∧ red axis split label = A (init.site label)) := by
  have order := init.site_order label
  have pos := colors axis split label
  dsimp only at order pos
  grind

theorem site_inj : Function.Injective init.site := by
  intro one two same
  have left := init.colored one
  have right := init.colored two
  rw [same] at left
  have := init.seed.apart init.star one two
  exact init.seed.identify (by grind) (by grind)

theorem site_price (label : Slot) :
    valence aux.ball (A (init.site label)) (Expansion.B (init.site label)) = degree label := by
  have price := (init.front label).2
  rcases init.site_order label with ⟨one,two⟩|⟨one,two⟩ <;> rw [one,two] at price
  · exact price
  exact Collar.reverse.trans price

def side (label : Slot) (flag : Bool) := step.side (init.site label) flag

theorem touches (label : Slot) (flag : Bool) :
    step.inc (blue axis split label) ∈ step.layer.r.base (init.side step label flag) ∧
    step.inc (red axis split label) ∈ step.layer.r.base (init.side step label flag) := by
  rcases init.colored label with ⟨one,two⟩|⟨one,two⟩ <;> rw [one,two]
  · exact step.ends _ _
  exact (step.ends _ _).symm

theorem side_pair {one two test : Slot} {left right flag : Bool} (ne : one ≠ two)
    (hit : init.side step one left = init.side step two right)
    (also : init.side step one left = init.side step test flag) : test = one ∨ test = two := by
  have first := init.touches step one left
  have second := init.touches step two right
  have third := init.touches step test flag
  rw [← hit] at second
  rw [← also] at third
  have apart (aa bb) := step.inc.injective.ne (init.seed.apart init.star aa bb)
  have diff : step.inc (blue axis split one) ≠ step.inc (blue axis split two) ∨
      step.inc (red axis split one) ≠ step.inc (red axis split two) := by
    by_contra! both
    exact ne (init.seed.identify (step.inc.injective both.1) (step.inc.injective both.2))
  rcases diff with diff|diff
  · have same := (three_only first.1 second.1 third.2 first.2 (apart _ _) (apart _ _) (apart _ _)
      (apart _ _)).resolve_left diff
    have more := (three_only first.1 second.1 third.2 second.2 (apart _ _) (apart _ _) (apart _ _)
      (apart _ _)).resolve_left diff
    by_cases eq : step.inc (blue axis split test) = step.inc (blue axis split two)
    · exact .inr (init.seed.identify (step.inc.injective eq) (step.inc.injective more))
    have alt := three_only third.1 first.1 second.1 first.2 eq (apart _ _) diff (apart _ _)
    exact .inl (init.seed.identify (step.inc.injective (alt.resolve_right (apart _ _)))
      (step.inc.injective same))
  have same := (three_only third.1 first.1 first.2 second.2 (apart _ _) (apart _ _) (apart _ _)
    (apart _ _)).resolve_right diff
  have more := (three_only third.1 second.1 first.2 second.2 (apart _ _) (apart _ _) (apart _ _)
    (apart _ _)).resolve_right diff
  by_cases eq : step.inc (red axis split test) = step.inc (red axis split two)
  · exact .inr (init.seed.identify (step.inc.injective more) (step.inc.injective eq))
  have alt := three_only third.2 first.2 second.2 first.1 eq (apart _ _).symm diff (apart _ _).symm
  exact .inl (init.seed.identify (step.inc.injective same)
    (step.inc.injective (alt.resolve_right (apart _ _).symm)))

end Start
end CFMP7.Flow.SeedPanel
