import Lean_Code.Foundations.Flow.SeedPanel
import Lean_Code.Foundations.Flow.DoubleNextSeed

noncomputable section
namespace CFMP7.Flow.SeedPanel
open Ball Combinatorics DoubleStep
open scoped Classical
variable {V : Type} {ball : Ball.Complex V} {axis : Tet V} {split : Split V}
  {pole across : Axis V} {marks : Marks V}

theorem revised_loaded (ball : Ball.Complex V) (axis : Tet V) (split : Split V) (pick : Map4 V)
    (flags : Slot → Bool) (key : Fin (Fintype.card ↥(live ball axis split))) :
    0 < ((revised ball axis split pick flags).bill key).2 := by
  change 0 < ((schedule ball axis split pick).bill key).2
  rw [bill]
  generalize ((number (live ball axis split)).symm key).val = slot
  rcases slot with arm | (arm | idx) <;> norm_num [ticket]

theorem arm_end_iff (panel : Panel ball pole across marks) (frame : Frame ball pole across)
    (num : Fin 5) (side facing : Fin 2) (flag rev back : Bool) :
    (if rev = flag then pole side else across facing) = endAt (armPair pole marks (num,side)) back ↔
      rev = flag ∧ rootDir (num,side) = back := by
  have read : endAt (armPair pole marks (num,side)) back =
      if rootDir (num,side) = back then pole side else marks num := by
    fin_cases side <;> cases back <;> rfl
  rw [read]
  split_ifs <;> simp [*,(atRoot (panel.faces num) side).1,(frame.cross side facing).1.symm,
    (panel.away num facing).symm]

variable [Fintype V] (linked : Linked ball pole across marks) (frame : Frame ball pole across)
  (long : LongConstruction ball) (ok : Qualified ball)

include linked frame long ok in
theorem Linked.active_iff (side facing : Fin 2) :
    ActiveArm ball pole across marks side facing ↔
      inner ball (armPair pole marks (nearIndex facing,side)).1
        (armPair pole marks (nearIndex facing,side)).2 := by
  have eq : ActiveArm ball pole across marks side facing ↔
      inner ball (pole side) (marks (nearIndex facing)) := by
    simp only [ActiveArm,linked.adj_iff frame long ok,exists_eq_left]
  rw [eq]
  fin_cases side
  · rfl
  exact ⟨Wave.inner_swap,Wave.inner_swap⟩

include linked frame long ok in
theorem Linked.adjacent_iff (side facing : Fin 2) :
    AdjacentWaist ball pole across marks (nearIndex facing,side) ↔
      inner ball (pole side) (across facing) := by
  have inj : Function.Injective nearIndex := by unfold Function.Injective; decide
  simp only [AdjacentWaist,linked.adj_iff frame long ok,inj.eq_iff,exists_eq_left']

end CFMP7.Flow.SeedPanel
