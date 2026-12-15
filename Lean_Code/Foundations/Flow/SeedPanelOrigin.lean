import Lean_Code.Foundations.Combinatorics.SeedStarDouble
import Lean_Code.Foundations.Combinatorics.RecenterTransfer
import Lean_Code.Foundations.Flow.DoubleStepLayout

noncomputable section
namespace CFMP7.Flow.SeedPanel
open Ball Flags Combinatorics Combinatorics.Component Combinatorics.StepTower DoubleStep
open scoped Classical

variable {T : Type} [Fintype T] {Q : Pairing T} {P : Realization.Pairing T}
attribute [local instance] Stage.finite Stage.live

def order (src : Stage Q) (home : src.Cell) (which : Pair) : Fin 4 → Fin 4 :=
  src.numbering home ∘ axes id which

theorem order_inj (src : Stage Q) (home : src.Cell) (which : Pair) :
    Function.Injective (order src home which) :=
  (src.numbering home).injective.comp (axes_inj Function.injective_id which)

theorem aligned (src : Stage Q) (home : src.Cell) (which : Pair) :
    src.verts home ∘ order src home which = axes home.val which := by
  rw [axes_comp home.val]
  funext idx
  exact congrArg home.val ((src.numbering home).symm_apply_apply _)

def Stars {V : Type} (ball : Ball.Complex V) (axis : Tet V) :=
  SeedStar.Double ball (axis 0) (axis 1) (axis 2) (axis 3)

structure Embedded (src aux : Stage Q) : Prop where
  covered : ∀ point, point ∈ src.overlap aux
  inj : Function.Injective (src.recenter aux)
  cells : ∀ cell : aux.Cell, ∃! block : src.Cell, src.tag block = aux.tag cell ∧
    src.verts block = src.recenter aux ∘ aux.verts cell

structure Origin (src : Stage Q) (home : src.Cell) (which : Pair)
    (aux : Stage Q) (base : aux.Cell) (axis : Tet aux.V) : Prop extends Embedded src aux where
  tag : src.tag home = aux.tag base
  straight : aux.verts base = base.val
  numbered : axis = base.val ∘ order src home which
  star : Stars aux.ball axis
  aligned : src.recenter aux ∘ axis = axes home.val which
  first : src.Transfers aux (axes home.val which 0) (axes home.val which 1) (axis 0) (axis 1)
  second : src.Transfers aux (axes home.val which 2) (axes home.val which 3) (axis 2) (axis 3)

variable {src aux : Stage Q} {axis : Tet aux.V}

theorem embed (large : ∀ edge, 7 ≤ target Q edge) (star : Stars aux.ball axis)
    {orig : Tet src.V}
    (first : src.Transfers aux (orig 0) (orig 1) (axis 0) (axis 1))
    (second : src.Transfers aux (orig 2) (orig 3) (axis 2) (axis 3)) : Embedded src aux := by
  have covered (point : aux.V) : point ∈ src.overlap aux := by
    obtain ⟨block,mem,hit⟩ := aux.used point
    rcases SeedStar.Double.cover star block mem with left | right
    · exact first.covered ⟨⟨block,mem⟩,left,hit⟩
    exact second.covered ⟨⟨block,mem⟩,right,hit⟩
  refine ⟨covered,fun left right => src.recenter_injOn aux large (covered left) (covered right),?_⟩
  intro cell
  have found : ∃ block : src.Cell, src.tag block = aux.tag cell := by
    rcases SeedStar.Double.cover star cell.val cell.property with left | right
    · obtain ⟨block,ok,_⟩ := first.cells cell left
      exact ⟨block,ok.1⟩
    obtain ⟨block,ok,_⟩ := second.cells cell right
    exact ⟨block,ok.1⟩
  obtain ⟨block,tag⟩ := found
  exact ⟨block,⟨tag,src.recenter_verts aux large tag⟩,
    fun _ hit => src.tag_injective large (hit.1.trans tag.symm)⟩

theorem origin (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    (src : Stage Q) (home : src.Cell) (which : Pair) (inside : Inside src.ball home.val which.1) :
    ∃ aux : Stage Q, ∃ base : aux.Cell, ∃ axis, Origin src home which aux base axis := by
  let perm := order src home which
  have inj := order_inj src home which
  obtain ⟨aux,base,same,straight,star⟩ := SeedStar.double seven rel (src.tag home) perm inj
  let axis := base.val ∘ perm
  have large := high seven rel
  have alignedAt (idx) : src.verts home (perm idx) = axes home.val which idx :=
    congrFun (aligned src home which) idx
  have along {left right : Fin 4} (diff : left ≠ right)
      (hi : inner src.ball (axes home.val which left) (axes home.val which right)) :
      src.Transfers aux (axes home.val which left) (axes home.val which right)
        (axis left) (axis right) := by
    rw [← alignedAt left,← alignedAt right] at hi ⊢
    have fiber := src.recenter_fiber aux large home base hi (inj.ne diff)
      (by rw [Stage.liftedEdge,Stage.liftedEdge,same])
    rw [straight] at fiber
    exact fiber
  have frame := axes_frame home.property which inside
  have left := along (left := 0) (right := 1) (by decide) frame.left
  have right := along (left := 2) (right := 3) (by decide) frame.right
  refine ⟨aux,base,axis,embed (axis := axis) (orig := axes home.val which) large star left right,
    same.symm,straight,rfl,star,?_,left,right⟩
  have center := src.recenter_verts aux large same.symm
  rw [straight] at center
  funext idx
  exact (congrFun center (perm idx)).symm.trans (alignedAt idx)

namespace Embedded
variable (incl : Embedded src aux)
include incl

theorem lifts (point : aux.V) : src.liftVertex (src.recenter aux point) = aux.liftVertex point :=
  src.lift_recenter aux (incl.covered point)

theorem blocks (cell : aux.Cell) : ∃ block : src.Cell, src.tag block = aux.tag cell ∧
    ∀ point ∈ Set.range cell.val, src.recenter aux point ∈ Set.range block.val := by
  obtain ⟨block,⟨tag,agree⟩,_⟩ := incl.cells cell
  refine ⟨block,tag,?_⟩
  rw [← aux.verts_range,← src.verts_range,agree]
  rintro _ ⟨idx,rfl⟩
  exact ⟨idx,rfl⟩

theorem edge {left right : aux.V} (adj : DoubleStep.Adj aux.ball left right) :
    DoubleStep.Adj src.ball (src.recenter aux left) (src.recenter aux right) := by
  obtain ⟨ne,block,mem,one,two⟩ := adj
  obtain ⟨other,_,moved⟩ := incl.blocks ⟨block,mem⟩
  exact ⟨incl.inj.ne ne,other.val,other.property,moved _ one,moved _ two⟩

theorem triangle {left right point : aux.V} (tri : face aux.ball left right point) :
    face src.ball (src.recenter aux left) (src.recenter aux right) (src.recenter aux point) := by
  obtain ⟨ne,diff,apart,block,mem,⟨one,two⟩,third⟩ := tri
  obtain ⟨other,_,moved⟩ := incl.blocks ⟨block,mem⟩
  exact ⟨incl.inj.ne ne,incl.inj.ne diff,incl.inj.ne apart,other.val,other.property,
    ⟨moved _ one,moved _ two⟩,moved _ third⟩

theorem corners {left right : aux.V} (adj : DoubleStep.Adj aux.ball left right) :
    ∃ (block : src.Cell) (cell : aux.Cell) (start stop : Fin 4),
      src.tag block = aux.tag cell ∧ src.verts block start = src.recenter aux left ∧
      src.verts block stop = src.recenter aux right ∧ aux.verts cell start = left ∧
      aux.verts cell stop = right ∧ start ≠ stop := by
  obtain ⟨ne,raw,mem,one,two⟩ := adj
  let cell : aux.Cell := ⟨raw,mem⟩
  obtain ⟨block,⟨tag,agree⟩,_⟩ := incl.cells cell
  have first := aux.verts_num cell one
  have last := aux.verts_num cell two
  refine ⟨block,cell,_,_,tag,?_,?_,first,last,?_⟩
  · rw [agree,Function.comp_apply,first]
  · rw [agree,Function.comp_apply,last]
  exact fun eq => ne (first.symm.trans ((congrArg (aux.verts cell) eq).trans last))

end Embedded
end CFMP7.Flow.SeedPanel
