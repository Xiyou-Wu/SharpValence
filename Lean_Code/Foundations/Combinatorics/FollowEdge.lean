import Lean_Code.Foundations.Combinatorics.RecenterTransfer

noncomputable section
namespace CFMP7.Combinatorics.StepTower.Stage
open Ball Flags Component
open scoped Classical
variable {T : Type} [Fintype T] {Q : Pairing T}
attribute [local instance] Stage.finite Stage.live

def Follows (src aux : Stage Q) (first last : src.V) (left right : aux.V) : Prop :=
  ∃ (home : src.Cell) (cell : aux.Cell) (start stop : Fin 4),
    src.tag home = aux.tag cell ∧ src.verts home start = first ∧ src.verts home stop = last ∧
    aux.verts cell start = left ∧ aux.verts cell stop = right ∧ start ≠ stop

variable {src aux dst : Stage Q} {first last : src.V} {left right : aux.V}

namespace Follows

theorem of_tag {home : src.Cell} {cell : aux.Cell} (tag : src.tag home = aux.tag cell)
    {start stop : Fin 4} (ne : start ≠ stop) :
    src.Follows aux (src.verts home start) (src.verts home stop)
      (aux.verts cell start) (aux.verts cell stop) :=
  ⟨home,cell,start,stop,tag,rfl,rfl,rfl,rfl,ne⟩

variable (pair : src.Follows aux first last left right)
include pair

theorem flip : src.Follows aux last first right left := by
  obtain ⟨home,cell,start,stop,tag,one,two,three,four,ne⟩ := pair
  exact ⟨home,cell,stop,start,tag,two,one,four,three,ne.symm⟩

theorem swap : aux.Follows src left right first last := by
  obtain ⟨home,cell,start,stop,tag,one,two,three,four,ne⟩ := pair
  exact ⟨cell,home,start,stop,tag.symm,three,four,one,two,ne⟩

theorem ne : first ≠ last := by
  obtain ⟨home,_,_,_,_,rfl,rfl,_,_,diff⟩ := pair
  exact (src.simple home).ne diff

theorem inc (step : Link aux dst) :
    src.Follows dst first last (step.inc left) (step.inc right) := by
  obtain ⟨home,cell,start,stop,tag,one,two,rfl,rfl,diff⟩ := pair
  exact ⟨home,step.lift cell,start,stop,tag.trans (step.tag_lift cell).symm,one,two,
    step.verts_lift cell start,step.verts_lift cell stop,diff⟩

theorem inner_inc (step : Link aux dst) : Ball.inner dst.ball (step.inc left) (step.inc right) := by
  obtain ⟨_,cell,_,_,_,_,_,rfl,rfl,diff⟩ := pair
  exact step.inner ((aux.simple cell).ne diff) cell.property ⟨aux.verts_mem _ _,aux.verts_mem _ _⟩

theorem lifts : src.liftVertex first = aux.liftVertex left ∧
    src.liftVertex last = aux.liftVertex right := by
  obtain ⟨home,cell,_,_,tag,rfl,rfl,rfl,rfl,_⟩ := pair
  simp only [src.liftVertex_verts,aux.liftVertex_verts,tag,and_self]

theorem ends (large : ∀ axis, 7 ≤ target Q axis) :
    src.recenter aux left = first ∧ src.recenter aux right = last := by
  obtain ⟨one,two⟩ := pair.lifts
  exact ⟨src.liftVertex_injective large ((src.lift_recenter aux ⟨_,one⟩).trans one.symm),
    src.liftVertex_injective large ((src.lift_recenter aux ⟨_,two⟩).trans two.symm)⟩

theorem transfers (large : ∀ axis, 7 ≤ target Q axis) (inside : Ball.inner src.ball first last) :
    src.Transfers aux first last left right := by
  obtain ⟨home,cell,_,_,tag,rfl,rfl,rfl,rfl,diff⟩ := pair
  exact src.recenter_fiber aux large home cell inside diff (by rw [liftedEdge,liftedEdge,tag])

theorem split (large : ∀ axis, 7 ≤ target Q axis) (step : Link aux dst)
    (inside : Ball.inner src.ball first last) {point : dst.V}
    (tri : Ball.face dst.ball (step.inc left) (step.inc right) point) :
    point ∈ src.overlap dst ∧ Ball.face src.ball first last (src.recenter dst point) ∧
      src.Follows dst first (src.recenter dst point) (step.inc left) point ∧
      src.Follows dst (src.recenter dst point) last point (step.inc right) := by
  have lifted := pair.inc step
  have move := lifted.transfers large inside
  obtain ⟨_,offLeft,offRight,block,mem,hit,extra⟩ := tri
  let cell : dst.Cell := ⟨block,mem⟩
  obtain ⟨home,⟨tag,ends,corners⟩,_⟩ := move.cells cell hit
  have matchPoint {vertex : dst.V} (ok : vertex ∈ Set.range cell.val) :
      src.verts home (dst.num cell vertex) = src.recenter dst vertex := by
    rw [corners,Function.comp_apply,dst.verts_num cell ok]
  have branch {one two : dst.V} (diff : one ≠ two) (start : one ∈ Set.range cell.val)
      (stop : two ∈ Set.range cell.val) :
      src.Follows dst (src.recenter dst one) (src.recenter dst two) one two := by
    refine ⟨home,cell,_,_,tag,matchPoint start,matchPoint stop,
      dst.verts_num cell start,dst.verts_num cell stop,?_⟩
    intro eq
    exact diff ((dst.verts_num cell start).symm.trans
      ((congrArg (dst.verts cell) eq).trans (dst.verts_num cell stop)))
  have front := branch offLeft hit.1 extra
  have back := branch offRight.symm extra hit.2
  rw [(lifted.ends large).1] at front
  rw [(lifted.ends large).2] at back
  refine ⟨move.covered ⟨cell,hit,extra⟩,
    ⟨inside.1,front.ne,back.ne.symm,_,home.property,ends,?_⟩,front,back⟩
  rw [← src.verts_range]
  exact ⟨_,matchPoint extra⟩

end Follows

variable (src)

theorem recenter_eq_iff (large : ∀ axis, 7 ≤ target Q axis)
    (one : left ∈ src.overlap aux) (two : right ∈ src.overlap aux) :
    src.recenter aux left = src.recenter aux right ↔ left = right :=
  ⟨src.recenter_injOn aux large one two,congrArg (src.recenter aux)⟩

theorem recenter_inc (step : Link aux dst) (point : aux.V) :
    src.recenter dst (step.inc point) = src.recenter aux point :=
  congrArg (Function.invFun src.liftVertex) (step.liftVertex_inc point)

theorem recenter_fresh (large : ∀ axis, 7 ≤ target Q axis) (step : Link aux dst)
    {point : dst.V} (hit : point ∈ src.overlap dst) (fresh : point ∉ Set.range step.inc) :
    src.liftVertex (src.recenter dst point) ∉ Set.range aux.liftVertex :=
  fun seen => fresh ((src.recenter_old_iff dst large step hit).mp seen)

theorem recenter_ne_old (large : ∀ axis, 7 ≤ target Q axis) (step : Link aux dst)
    {point : dst.V} (hit : point ∈ src.overlap dst) (fresh : point ∉ Set.range step.inc)
    {old : src.V} (seen : old ∈ aux.overlap src) : src.recenter dst point ≠ old := by
  rintro rfl
  exact src.recenter_fresh large step hit fresh seen

def remaining (aux : Stage Q) : ℕ :=
  (Finset.univ.filter fun point : src.V => src.liftVertex point ∉ Set.range aux.liftVertex).card

theorem remaining_lt (large : ∀ axis, 7 ≤ target Q axis) (step : Link aux dst)
    {point : dst.V} (hit : point ∈ src.overlap dst) (fresh : point ∉ Set.range step.inc) :
    src.remaining dst < src.remaining aux := by
  unfold remaining
  apply Finset.card_lt_card
  constructor
  · intro vertex unseen
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rintro ⟨old,eq⟩
    exact (Finset.mem_filter.mp unseen).2 ⟨step.inc old,(step.liftVertex_inc old).trans eq⟩
  intro sub
  have lost := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,src.recenter_fresh large step hit fresh⟩)
  exact (Finset.mem_filter.mp lost).2 ⟨point,(src.lift_recenter dst hit).symm⟩

private theorem common_stage (large : ∀ axis, 7 ≤ target Q axis)
    (home : src.Cell) {sheet : Sheet Q} (path : Gallery (restricted Q) (src.tag home) sheet) :
    ∃ mid : Stage Q, src.tag home ∈ mid.seen ∧ sheet ∈ mid.seen := by
  induction path with
  | start => exact ⟨src,⟨home,rfl⟩,⟨home,rfl⟩⟩
  | step _ side prev =>
    obtain ⟨mid,kept,seen⟩ := prev
    obtain ⟨next,⟨link⟩⟩ := mid.next large
    exact ⟨next,link.keep kept,link.add seen side⟩

variable {src}

theorem liftedEdge_eq_of_lifts (large : ∀ axis, 7 ≤ target Q axis)
    {home : src.Cell} {cell : aux.Cell} {start stop front back : Fin 4} (diff : start ≠ stop)
    (one : src.liftVertex (src.verts home start) = aux.liftVertex (aux.verts cell front))
    (two : src.liftVertex (src.verts home stop) = aux.liftVertex (aux.verts cell back)) :
    src.liftedEdge home start stop = aux.liftedEdge cell front back := by
  rw [src.liftVertex_verts,aux.liftVertex_verts] at one two
  let component : Vertex (restricted Q) → Quotient (Gallery.rel (restricted Q)) :=
    Quot.lift (fun corner => Quotient.mk (Gallery.rel (restricted Q)) corner.1) (by
      intro first second adj
      cases adj with
      | face side idx miss =>
        exact Quotient.sound (Gallery.step (P := restricted Q) (a := side.1) .start side.2))
  have path : Gallery (restricted Q) (src.tag home) (aux.tag cell) :=
    Quotient.exact (s := Gallery.rel (restricted Q)) (congrArg component one)
  obtain ⟨mid,⟨old,tagOld⟩,⟨other,tagOther⟩⟩ := src.common_stage large home path
  unfold liftedEdge
  rw [← tagOld,← tagOther]
  apply mid.sameEdge old other start stop front back diff
  · apply mid.liftVertex_injective large
    rw [mid.liftVertex_verts,mid.liftVertex_verts,tagOld,tagOther,one]
  apply mid.liftVertex_injective large
  rw [mid.liftVertex_verts,mid.liftVertex_verts,tagOld,tagOther,two]

private theorem pair_corners (stage : Stage Q) {one two : stage.V}
    (pair : ∃ block ∈ stage.ball.blocks, contains block one two) :
    ∃ (cell : stage.Cell) (start stop : Fin 4),
      stage.verts cell start = one ∧ stage.verts cell stop = two := by
  obtain ⟨block,mem,left,right⟩ := pair
  exact ⟨⟨block,mem⟩,_,_,stage.verts_num _ left,stage.verts_num _ right⟩

theorem Follows.of_lifts (large : ∀ axis, 7 ≤ target Q axis) (inside : Ball.inner src.ball first last)
    (pair : ∃ block ∈ aux.ball.blocks, contains block left right)
    (one : src.liftVertex first = aux.liftVertex left)
    (two : src.liftVertex last = aux.liftVertex right) : src.Follows aux first last left right := by
  have diff : left ≠ right := fun eq => inside.1 (src.liftVertex_injective large
    (one.trans ((congrArg aux.liftVertex eq).trans two.symm)))
  obtain ⟨home,start,stop,rfl,rfl⟩ := src.pair_corners inside.2.1
  obtain ⟨cell,front,back,rfl,rfl⟩ := aux.pair_corners pair
  have sep : start ≠ stop := fun eq => inside.1 (congrArg (src.verts home) eq)
  have ne : front ≠ back := fun eq => diff (congrArg (aux.verts cell) eq)
  have same := liftedEdge_eq_of_lifts large sep one two
  obtain ⟨other,tag,_⟩ := src.inner_edge_fiber home inside ne same
  refine ⟨other,cell,front,back,tag,?_,?_,rfl,rfl,ne⟩
  · apply src.liftVertex_injective large
    rw [one,src.liftVertex_verts,aux.liftVertex_verts,tag]
  apply src.liftVertex_injective large
  rw [two,src.liftVertex_verts,aux.liftVertex_verts,tag]

theorem Follows.of_lifts_inc (large : ∀ axis, 7 ≤ target Q axis) (step : Link aux dst)
    (diff : first ≠ last) (here : ∃ block ∈ src.ball.blocks, contains block first last)
    (there : ∃ block ∈ aux.ball.blocks, contains block left right)
    (one : src.liftVertex first = aux.liftVertex left)
    (two : src.liftVertex last = aux.liftVertex right) :
    src.Follows dst first last (step.inc left) (step.inc right) := by
  have ne : left ≠ right := fun eq => diff (src.liftVertex_injective large
    (one.trans ((congrArg aux.liftVertex eq).trans two.symm)))
  obtain ⟨_,mem,hit⟩ := there
  exact (Follows.of_lifts large (step.inner ne mem hit) here
    ((step.liftVertex_inc left).trans one.symm) ((step.liftVertex_inc right).trans two.symm)).swap

end CFMP7.Combinatorics.StepTower.Stage
