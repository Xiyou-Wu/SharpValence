import Lean_Code.Foundations.Flow.SeedPanelOrder

noncomputable section
namespace CFMP7.Flow.SeedPanel
open Ball Flags Combinatorics Combinatorics.Component Combinatorics.StepTower DoubleStep
open scoped Classical

variable {T : Type} [Fintype T] {Q : Pairing T} {P : Realization.Pairing T}
attribute [local instance] Stage.finite Stage.live

def project (src aux : Stage Q) (split : Split aux.V) : Split src.V :=
  emptyBatch (src.recenter aux ∘ split.x) (src.recenter aux ∘ split.y)

structure Start (src : Stage Q) (home : src.Cell) (which : Pair) (aux : Stage Q) (base : aux.Cell)
    (axis : Tet aux.V) (split : Split aux.V) (initial : Split src.V) : Prop
    extends Origin src home which aux base axis where
  empty : split.n = 0
  projected : initial = project src aux split
  seed : Selected aux.ball axis split
  source : Selected src.ball (axes home.val which) initial

variable {src aux : Stage Q} {home : src.Cell} {which : Pair} {base : aux.Cell}
  {axis : Tet aux.V} {split : Split aux.V} {initial : Split src.V}

theorem Origin.renumbered (root : Origin src home which aux base axis) :
    axis = axes (base.val ∘ src.numbering home) which ∧
      src.recenter aux ∘ (base.val ∘ src.numbering home) = home.val := by
  have eq : axis = axes (base.val ∘ src.numbering home) which := by
    rw [root.numbered,axes_comp]
    rfl
  refine ⟨eq,?_⟩
  have seen := root.aligned
  rw [eq,axes_comp (base.val ∘ src.numbering home),axes_comp home.val] at seen
  funext idx
  obtain ⟨pos,rfl⟩ := (Finite.injective_iff_bijective.mp (axes_inj Function.injective_id which)).2 idx
  exact congrFun seen pos

theorem Embedded.linked (incl : Embedded src aux) {pole across : Axis aux.V}
    {marks : Marks aux.V} (chosen : Linked aux.ball pole across marks) :
    Linked src.ball (src.recenter aux ∘ pole) (src.recenter aux ∘ across)
      (src.recenter aux ∘ marks) := by
  refine ⟨⟨incl.inj.comp chosen.inj,fun idx => incl.triangle (chosen.faces idx),
    fun idx side => incl.inj.ne (chosen.away idx side),?_⟩,fun side => incl.edge (chosen.near side)⟩
  intro idx small
  obtain ⟨side,adj⟩ := chosen.terminal idx small
  exact ⟨side,incl.edge adj⟩

theorem Embedded.projected (incl : Embedded src aux) (chosen : Selected aux.ball axis split)
    {orig : Tet src.V} (aligned : src.recenter aux ∘ axis = orig)
    (frame : Frame src.ball (lhs orig) (rhs orig)) : Selected src.ball orig (project src aux split) := by
  have left : src.recenter aux ∘ lhs axis = lhs orig := by
    rw [← aligned]
    funext side
    fin_cases side <;> rfl
  have right : src.recenter aux ∘ rhs axis = rhs orig := by
    rw [← aligned]
    funext side
    fin_cases side <;> rfl
  have one := incl.linked chosen.first
  have two := incl.linked chosen.second
  rw [left,right] at one two
  exact ⟨frame,one,two⟩

theorem start (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    (src : Stage Q) (home : src.Cell) (which : Pair) (inside : Inside src.ball home.val which.1) :
    ∃ aux : Stage Q, ∃ base : aux.Cell, ∃ axis split initial,
      Start src home which aux base axis split initial := by
  obtain ⟨aux,base,axis,root⟩ := origin seven rel src home which inside
  obtain ⟨first,second,chosen⟩ := root.star.select aux.long aux.ok
  exact ⟨aux,base,axis,emptyBatch first second,project src aux (emptyBatch first second),
    root,rfl,rfl,chosen,root.toEmbedded.projected chosen root.aligned
      (axes_frame home.property which inside)⟩

theorem Selected.edge {V : Type} {ball : Ball.Complex V} {frame : Tet V} {batch : Split V}
    (chosen : Selected ball frame batch) (slot : Slot) :
    DoubleStep.Adj ball (DoubleStep.ends frame batch slot).1 (DoubleStep.ends frame batch slot).2 := by
  rcases slot with arm | (arm | idx)
  · exact chosen.first.toPanel.edge arm
  · exact chosen.second.toPanel.edge arm
  exact chosen.frame.cross (pair idx).1 (pair idx).2

namespace Start
variable (init : Start src home which aux base axis split initial)
include init

theorem ends (slot : Slot) : DoubleStep.ends (axes home.val which) initial slot =
    Prod.map (src.recenter aux) (src.recenter aux) (DoubleStep.ends axis split slot) := by
  rw [init.projected,← init.aligned]
  rcases slot with arm | (arm | idx)
  · obtain ⟨idx,side⟩ := arm
    fin_cases side <;> rfl
  · obtain ⟨idx,side⟩ := arm
    fin_cases side <;> rfl
  fin_cases idx <;> rfl

theorem front (slot : Slot) : SeedStar.Front aux.ball (DoubleStep.ends axis split slot).1
    (DoubleStep.ends axis split slot).2 (degree slot) :=
  init.star.front init.seed.core aux.long aux.ok slot

theorem corners (slot : Slot) :
    ∃ (block : src.Cell) (cell : aux.Cell) (start stop : Fin 4),
      src.tag block = aux.tag cell ∧
      src.verts block start = (DoubleStep.ends (axes home.val which) initial slot).1 ∧
      src.verts block stop = (DoubleStep.ends (axes home.val which) initial slot).2 ∧
      aux.verts cell start = (DoubleStep.ends axis split slot).1 ∧
      aux.verts cell stop = (DoubleStep.ends axis split slot).2 ∧ start ≠ stop := by
  rw [init.ends slot]
  exact init.toEmbedded.corners (init.seed.edge slot)

end Start
end CFMP7.Flow.SeedPanel
