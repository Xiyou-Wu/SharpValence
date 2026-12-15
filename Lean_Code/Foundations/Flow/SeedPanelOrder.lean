import Lean_Code.Foundations.Flow.SeedPanelOrigin

noncomputable section
namespace CFMP7.Flow.SeedPanel
open Ball Combinatorics DoubleStep Curvature Wave Finset
open scoped Classical

def nearIndex : Fin 2 → Fin 5 := ![0,1]

structure Linked {V : Type} (ball : Ball.Complex V) (pole across : Axis V) (marks : Marks V) :
    Prop extends Panel ball pole across marks where
  near : ∀ side, DoubleStep.Adj ball (across side) (marks (nearIndex side))

structure Selected {V : Type} (ball : Ball.Complex V) (axis : Tet V) (split : Split V) : Prop where
  frame : Frame ball (lhs axis) (rhs axis)
  first : Linked ball (lhs axis) (rhs axis) split.x
  second : Linked ball (rhs axis) (lhs axis) split.y

variable {V : Type} {ball : Ball.Complex V} {pole across : Axis V} {marks : Marks V}
  {axis : Tet V} {split : Split V}

theorem Selected.core (chosen : Selected ball axis split) : Core ball axis split :=
  ⟨chosen.frame,chosen.first.toPanel,chosen.second.toPanel⟩

theorem Stars.frame (star : Stars ball axis) : Frame ball (lhs axis) (rhs axis) := by
  unfold Stars at star
  obtain ⟨block,mem,support⟩ := star.center
  refine ⟨star.first,star.second,?_⟩
  intro left right
  have one : lhs axis left = axis 0 ∨ lhs axis left = axis 1 := by fin_cases left <;> simp [lhs]
  have two : rhs axis right = axis 2 ∨ rhs axis right = axis 3 := by fin_cases right <;> simp [rhs]
  refine ⟨star.apart _ _ one two,block,mem,?_⟩
  simp only [contains,support,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem Linked.block (linked : Linked ball pole across marks) (frame : Frame ball pole across)
    (long : LongConstruction ball) (side : Fin 2) :
    ∃ block ∈ ball.blocks, contains block (pole 0) (pole 1) ∧
      contains block (across side) (marks (nearIndex side)) := by
  have tri := linked.faces (nearIndex side)
  obtain ⟨_,_,_,_,_,_,block,mem,one,two,three,four⟩ := clique (from_long long) long.shell
    (frame.axis 0) (frame.cross 0 side) (atRoot tri 0) (frame.cross 1 side) (atRoot tri 1)
    (linked.near side)
  exact ⟨block,mem,⟨one,two⟩,three,four⟩

variable [Fintype V]

theorem unique_mark (panel : Panel ball pole across marks) (frame : Frame ball pole across)
    (long : LongConstruction ball) (ok : Qualified ball) {side : Fin 2} {first last : Fin 5}
    (one : DoubleStep.Adj ball (across side) (marks first))
    (two : DoubleStep.Adj ball (across side) (marks last)) : first = last := by
  let common := third ball (pole 0) (pole 1) (across side)
  have few : common.card ≤ 2 := third_bound long ok (frame.tri long 0 side)
  have back : across (bar side) ∈ common :=
    mem_third.mpr ⟨frame.cross 0 _,frame.cross 1 _,frame.rev.axis side⟩
  have here {idx : Fin 5} (adj : DoubleStep.Adj ball (across side) (marks idx)) :
      marks idx ∈ common.erase (across (bar side)) :=
    mem_erase.mpr ⟨panel.away idx _,mem_third.mpr
      ⟨atRoot (panel.faces idx) 0,atRoot (panel.faces idx) 1,adj⟩⟩
  have bound : (common.erase (across (bar side))).card ≤ 1 := by
    rw [card_erase_of_mem back]
    omega
  exact panel.inj (card_le_one.mp bound _ (here one) _ (here two))

theorem Linked.adj_iff (linked : Linked ball pole across marks) (frame : Frame ball pole across)
    (long : LongConstruction ball) (ok : Qualified ball) (side : Fin 2) (idx : Fin 5) :
    DoubleStep.Adj ball (across side) (marks idx) ↔ idx = nearIndex side := by
  refine ⟨fun adj => unique_mark linked.toPanel frame long ok adj (linked.near side),?_⟩
  rintro rfl
  exact linked.near side

theorem select (frame : Frame ball pole across) (long : LongConstruction ball)
    (ok : Qualified ball) : ∃ marks, Linked ball pole across marks := by
  obtain ⟨marks,panel⟩ := frame.select long ok
  obtain ⟨left,one⟩ := panel.terminal 0 (by decide)
  obtain ⟨right,two⟩ := panel.terminal 1 (by decide)
  have diff : left ≠ right := by
    rintro rfl
    exact (by decide : (0 : Fin 5) ≠ 1) (unique_mark panel frame long ok one two)
  have sorted : ∃ perm : Equiv.Perm (Fin 5), ∀ side,
      DoubleStep.Adj ball (across side) (marks (perm (nearIndex side))) := by
    fin_cases left <;> fin_cases right
    · exact (diff rfl).elim
    · refine ⟨Equiv.refl _,?_⟩
      intro side
      fin_cases side
      · exact one
      exact two
    · refine ⟨Equiv.swap 0 1,?_⟩
      intro side
      fin_cases side
      · simpa [nearIndex] using two
      simpa [nearIndex] using one
    exact (diff rfl).elim
  obtain ⟨perm,near⟩ := sorted
  refine ⟨marks ∘ perm,⟨panel.inj.comp perm.injective,fun idx => panel.faces (perm idx),
    fun idx => panel.away (perm idx),?_⟩,near⟩
  intro idx small
  fin_cases idx <;> first | exact ⟨0,near 0⟩ | exact ⟨1,near 1⟩ | contradiction

theorem Stars.select (star : Stars ball axis) (long : LongConstruction ball) (ok : Qualified ball) :
    ∃ first second, Selected ball axis (emptyBatch first second) := by
  obtain ⟨first,one⟩ := SeedPanel.select star.frame long ok
  obtain ⟨second,two⟩ := SeedPanel.select star.frame.rev long ok
  exact ⟨first,second,star.frame,one,two⟩

def degree : Slot → ℕ
  | .inl _ | .inr (.inl _) => 2
  | .inr (.inr _) => 3

theorem arm_front (star : StepTower.SeedStar.Double ball (pole 0) (pole 1) (across 0) (across 1))
    (panel : Panel ball pole across marks) (long : LongConstruction ball) (ok : Qualified ball)
    (arm : Arm) : StepTower.SeedStar.Front ball (armPair pole marks arm).1 (armPair pole marks arm).2 2 := by
  have fronts := star.spokes ok long (panel.faces arm.1) (panel.away arm.1 0) (panel.away arm.1 1)
  unfold armPair
  split
  · exact fronts.1
  exact fronts.2

theorem Stars.front (star : Stars ball axis) (chosen : Core ball axis split)
    (long : LongConstruction ball) (ok : Qualified ball) (slot : Slot) :
    StepTower.SeedStar.Front ball (DoubleStep.ends axis split slot).1
      (DoubleStep.ends axis split slot).2 (degree slot) := by
  unfold Stars at star
  rcases slot with arm | (arm | idx)
  · exact arm_front star chosen.first long ok arm
  · exact arm_front star.swap chosen.second long ok arm
  rw [waist_eq]
  apply star.waist ok long <;> fin_cases idx <;> simp [waist]

end CFMP7.Flow.SeedPanel
