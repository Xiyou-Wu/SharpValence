import Lean_Code.Foundations.Combinatorics.Recenter

noncomputable section
namespace CFMP7.Combinatorics.StepTower.Stage
open Ball Flags Component Winding.Relative
open scoped Classical
variable {T : Type} [Fintype T] {Q : Pairing T} (src : Stage Q)
attribute [local instance] Stage.finite Stage.live

abbrev liftedEdge (cell : src.Cell) (first last : Fin 4) :=
  Glue.lookup (edge (restricted Q)) (src.tag cell) first last

theorem inner_neighbor (cell : src.Cell) {first last side : Fin 4}
    (inside : Ball.inner src.ball (src.verts cell first) (src.verts cell last))
    (one : first ≠ side) (two : last ≠ side) : ∃ other, src.Neighbors cell other side := by
  have diff : first ≠ last := fun eq => inside.1 (congrArg (src.verts cell) eq)
  have pick : ∀ first last side : Fin 4, ∃ third : Fin 4,
      first ≠ third ∧ last ≠ third ∧ third ≠ side := by decide
  obtain ⟨third,neFirst,neLast,three⟩ := pick first last side
  have all (idx : Fin 4) (miss : idx ≠ side) : idx = first ∨ idx = last ∨ idx = third := by
    obtain ⟨front,mid,back,_,_,_,cover⟩ := sides side
    have firstIn := (cover _).mp one
    have lastIn := (cover _).mp two
    have thirdIn := (cover _).mp three
    have idxIn := (cover _).mp miss
    grind only
  have triple : Triple cell.val (src.verts cell first) (src.verts cell last) (src.verts cell third) :=
    ⟨⟨src.verts_mem _ _,src.verts_mem _ _⟩,src.verts_mem _ _⟩
  by_contra none
  apply inside.2.2
  refine ⟨_,⟨inside.1,(src.simple cell).ne neFirst,(src.simple cell).ne neLast,_,cell.property,triple⟩,
    _,⟨cell.property,triple⟩,?_⟩
  rintro block ⟨mem,⟨left,right⟩,extra⟩
  by_contra diff
  refine none ⟨⟨block,mem⟩,fun eq => diff (congrArg Subtype.val eq.symm),?_⟩
  intro idx miss
  rcases all idx miss with rfl|rfl|rfl
  · exact left
  · exact right
  exact extra

private def Tracks (left right : src.V) (flag : Flag (Sheet Q)) :=
  ∃ cell : src.Cell, src.tag cell = flag.1.1 ∧ ∃ tip : Bool,
    src.verts cell (Slot.endVertex flag tip) = left ∧
    src.verts cell (Slot.endVertex flag (!tip)) = right

private theorem tracks_linked {left right : src.V} (inside : Ball.inner src.ball left right)
    {start goal : Flag (Sheet Q)} (hit : src.Tracks left right start)
    (path : Linked (restricted Q) start goal) : src.Tracks left right goal := by
  induction path with
  | start => exact hit
  | @flip flag _ prev =>
    obtain ⟨cell,tag,tip,one,two⟩ := prev
    refine ⟨cell,tag,!tip,?_,?_⟩
    · rw [Slot.B_end,one]
    rw [Slot.B_end flag (!tip),two]
  | @cross flag _ prev =>
    obtain ⟨cell,tag,tip,one,two⟩ := prev
    have miss (endpt : Bool) : Slot.endVertex flag endpt ≠ flag.1.2 :=
      (by decide : ∀ side pos, Flags.vertex (side,pos) ≠ side) _ _
    have here : Ball.inner src.ball (src.verts cell (Slot.endVertex flag tip))
        (src.verts cell (Slot.endVertex flag (!tip))) := by rwa [one,two]
    obtain ⟨other,near⟩ := src.inner_neighbor cell here (miss tip) (miss (!tip))
    obtain ⟨mate,agree⟩ := src.across near
    rw [tag,Prod.mk.eta] at mate agree
    have move (endpt : Bool) :
        src.verts other (Slot.endVertex (G (restricted Q) flag) (!endpt)) =
          src.verts cell (Slot.endVertex flag endpt) := by
      rw [Dye.cross_end]
      exact (agree _ (miss endpt)).symm
    exact ⟨other,mate.symm,!tip,(move tip).trans one,(move (!tip)).trans two⟩

omit [Fintype T] in
private theorem edge_flag (sheet : Sheet Q) {first last : Fin 4} (ne : first ≠ last) :
    ∃ flag : Flag (Sheet Q), flag.1.1 = sheet ∧ Slot.endVertex flag false = first ∧
      Slot.endVertex flag true = last ∧
      edge (restricted Q) flag = Glue.lookup (edge (restricted Q)) sheet first last := by
  have chooseFlag : ∀ first last : Fin 4, first ≠ last → ∃ pos : Local,
      Flags.vertex pos = first ∧ Flags.vertex (turn pos) = last := by decide
  obtain ⟨pos,rfl,rfl⟩ := chooseFlag first last ne
  exact ⟨liftAt sheet pos,rfl,rfl,rfl,
    (Glue.lookup_vertex (edge_connected (restricted Q)) (sheet,pos.1) pos.2).symm⟩

theorem inner_flag_fiber (cell : src.Cell) {first last : Fin 4}
    (inside : Ball.inner src.ball (src.verts cell first) (src.verts cell last))
    (flag : Flag (Sheet Q)) (same : edge (restricted Q) flag = src.liftedEdge cell first last) :
    ∃ other : src.Cell, src.tag other = flag.1.1 ∧ ∃ tip : Bool,
      src.verts other (Slot.endVertex flag tip) = src.verts cell first ∧
      src.verts other (Slot.endVertex flag (!tip)) = src.verts cell last := by
  obtain ⟨initial,tag,one,two,axis⟩ := edge_flag (src.tag cell)
    (show first ≠ last from fun eq => inside.1 (congrArg (src.verts cell) eq))
  have path := (edge_connected (restricted Q)).reach initial flag (same.trans axis.symm)
  exact src.tracks_linked inside ⟨cell,tag.symm,false,congrArg _ one,congrArg _ two⟩ path

theorem inner_edge_fiber (cell : src.Cell) {first last : Fin 4}
    (inside : Ball.inner src.ball (src.verts cell first) (src.verts cell last))
    {sheet : Sheet Q} {left right : Fin 4} (ne : left ≠ right)
    (same : src.liftedEdge cell first last = Glue.lookup (edge (restricted Q)) sheet left right) :
    ∃ other : src.Cell, src.tag other = sheet ∧
      ((src.verts other left = src.verts cell first ∧ src.verts other right = src.verts cell last) ∨
       (src.verts other right = src.verts cell first ∧ src.verts other left = src.verts cell last)) := by
  obtain ⟨flag,tag,one,two,axis⟩ := edge_flag sheet ne
  obtain ⟨other,eq,tip,ends⟩ := src.inner_flag_fiber cell inside flag (axis.trans same.symm)
  refine ⟨other,eq.trans tag,?_⟩
  cases tip
  · exact .inl (by simpa only [Bool.not_false,one,two] using ends)
  exact .inr (by simpa only [Bool.not_true,one,two] using ends)

theorem inner_incident (aux : Stage Q) (home : src.Cell) (start : aux.Cell)
    {first last left right : Fin 4}
    (inside : Ball.inner src.ball (src.verts home first) (src.verts home last)) (ne : left ≠ right)
    (same : src.liftedEdge home first last = aux.liftedEdge start left right)
    (cell : aux.Cell) (hit : contains cell.val (aux.verts start left) (aux.verts start right)) :
    ∃ other : src.Cell, src.tag other = aux.tag cell ∧
      contains other.val (src.verts home first) (src.verts home last) ∧
      ∀ idx, src.liftVertex (src.verts other idx) = aux.liftVertex (aux.verts cell idx) := by
  obtain ⟨one,two⟩ := hit
  rw [← aux.verts_range] at one two
  obtain ⟨pos,eqPos⟩ := one
  obtain ⟨neg,eqNeg⟩ := two
  have diff : pos ≠ neg := fun eq => (aux.simple start).ne ne
    (eqPos.symm.trans ((congrArg (aux.verts cell) eq).trans eqNeg))
  have axis := aux.sameEdge start cell left right pos neg ne eqPos.symm eqNeg.symm
  obtain ⟨other,tag,ends⟩ := src.inner_edge_fiber home inside diff (same.trans axis)
  refine ⟨other,tag,?_,fun idx => ?_⟩
  · unfold contains
    rw [← src.verts_range]
    rcases ends with ⟨one,two⟩|⟨one,two⟩ <;> exact ⟨⟨_,one⟩,⟨_,two⟩⟩
  rw [src.liftVertex_verts,aux.liftVertex_verts,tag]

end CFMP7.Combinatorics.StepTower.Stage
