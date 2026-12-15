import Lean_Code.Foundations.Flow.PanelChart
import Lean_Code.Foundations.Flow.PanelModeLabels

noncomputable section
namespace CFMP7.Flow.SeedPanel
open Ball Combinatorics DoubleStep ShellRoute
open scoped Classical
variable {V : Type} {ball : Ball.Complex V} {axis : Tet V} {split : Split V}

def root (idx : Fin 4) (flag : Bool) :=
  if flag then rootDir (nearIndex (pair idx).1,(pair idx).2)
  else rootDir (nearIndex (pair idx).2,(pair idx).1)

theorem flank_hint (ball : Ball.Complex V) (axis : Tet V) (split : Split V) (idx : Fin 4)
    (flag : Bool) (pos : Fin 4) : hintAt ball axis split (flank idx flag) pos = some (root idx flag) := by
  cases flag <;> rfl

theorem Selected.meeting (chosen : Selected ball axis split) (idx : Fin 4) (flag rev back : Bool) :
    endAt (DoubleStep.ends axis split (belt idx)) rev = endAt (DoubleStep.ends axis split (flank idx flag)) back ↔
      rev = flag ∧ root idx flag = back := by
  cases flag
  · have eq := arm_end_iff chosen.first.toPanel chosen.frame (nearIndex (pair idx).2)
      (pair idx).1 (pair idx).2 false rev back
    cases rev <;> exact eq
  have eq := arm_end_iff chosen.second.toPanel chosen.frame.rev (nearIndex (pair idx).1)
    (pair idx).2 (pair idx).1 true rev back
  cases rev <;> exact eq

theorem belt_row_iff (flags : Slot → Bool) (slot : Slot) :
    (retag flags slot).1 = .waist ↔ ∃ idx, slot = belt idx := by
  constructor
  · intro waist
    rcases rate_cases flags slot with ⟨idx,eq,_⟩|⟨idx,flag,eq,row⟩|row
    · exact ⟨idx,eq⟩
    · rw [row] at waist
      unfold near at waist
      split at waist <;> contradiction
    rw [row] at waist
    contradiction
  rintro ⟨idx,rfl⟩
  rfl

theorem flank_row (flags : Slot → Bool) (idx : Fin 4) (flag : Bool) :
    (retag flags (flank idx flag)).1 = near (flags (flank idx flag)) := by
  fin_cases idx <;> cases flag <;> rfl

variable [Fintype V] (chosen : Selected ball axis split) (long : LongConstruction ball) (ok : Qualified ball)
include chosen long ok

theorem Selected.belt_hint (idx : Fin 4) (flag rev : Bool) :
    hintAt ball axis split (belt idx) (highSlot flag) = some rev ↔
      flank idx flag ∈ live ball axis split ∧ rev = flag := by
  rw [live_iff]
  cases flag
  · simp only [belt,hintAt,highSlot,Bool.false_eq_true,if_false,if_true,flank,DoubleStep.ends,
      chosen.first.active_iff chosen.frame long ok]
    split <;> simp_all only [Option.some.injEq,true_and,false_and,reduceCtorEq,eq_comm]
  simp only [belt,hintAt,highSlot,if_true,show (3 : Fin 4) ≠ 2 by decide,if_false,flank,DoubleStep.ends,
    chosen.second.active_iff chosen.frame.rev long ok]
  split <;> simp_all only [Option.some.injEq,true_and,false_and,reduceCtorEq,eq_comm]

theorem Selected.flank_live (idx : Fin 4) (flag : Bool) :
    mask ball axis split (flank idx flag) = true ↔ belt idx ∈ live ball axis split := by
  rw [live_iff]
  cases flag
  · simp only [flank,Bool.false_eq_true,if_false,mask,decide_eq_true_eq,belt,DoubleStep.ends]
    exact chosen.first.adjacent_iff chosen.frame long ok _ _
  simp only [flank,if_true,mask,decide_eq_true_eq,belt,DoubleStep.ends]
  exact (chosen.second.adjacent_iff chosen.frame.rev long ok _ _).trans ⟨Wave.inner_swap,Wave.inner_swap⟩

theorem Selected.private_iff (slot : Slot) :
    (retag (mask ball axis split) slot).1 = .nearPrivate ↔
      ∃ idx flag, slot = flank idx flag ∧ belt idx ∈ live ball axis split := by
  have test (idx : Fin 4) (flag : Bool) :
      (retag (mask ball axis split) (flank idx flag)).1 = .nearPrivate ↔ belt idx ∈ live ball axis split := by
    rw [flank_row,← chosen.flank_live long ok idx flag]
    cases mask ball axis split (flank idx flag) <;> simp [near]
  constructor
  · intro row
    rcases rate_cases (mask ball axis split) slot with ⟨_,_,eq⟩|⟨idx,flag,rfl,_⟩|eq
    · rw [eq] at row
      contradiction
    · exact ⟨idx,flag,rfl,(test idx flag).mp row⟩
    rw [eq] at row
    contradiction
  rintro ⟨idx,flag,rfl,mem⟩
  exact (test idx flag).mpr mem

end CFMP7.Flow.SeedPanel
