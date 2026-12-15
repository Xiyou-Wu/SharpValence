import Lean_Code.Foundations.Combinatorics.RecenterEdge

noncomputable section
namespace CFMP7.Combinatorics.StepTower.Stage
open Ball Flags Component
open scoped Classical
variable {T : Type} [Fintype T] {Q : Pairing T} {P : Realization.Pairing T}
attribute [local instance] Stage.finite Stage.live

theorem Link.liftVertex_inc {prev aux : Stage Q} (step : Link prev aux) (point : prev.V) :
    aux.liftVertex (step.inc point) = prev.liftVertex point := by
  obtain ⟨cell,idx,rfl⟩ := prev.corner_exists point
  rw [← step.verts_lift,aux.liftVertex_verts,prev.liftVertex_verts,step.tag_lift]

variable (src aux : Stage Q)

def overlap : Set aux.V := aux.liftVertex ⁻¹' Set.range src.liftVertex

def recenter : aux.V → src.V := Function.invFun src.liftVertex ∘ aux.liftVertex

theorem lift_recenter {point : aux.V} (hit : point ∈ src.overlap aux) :
    src.liftVertex (src.recenter aux point) = aux.liftVertex point := Function.invFun_eq hit

theorem recenter_injOn (large : ∀ axis, 7 ≤ target Q axis) :
    Set.InjOn (src.recenter aux) (src.overlap aux) := by
  intro left one right two eq
  apply aux.liftVertex_injective large
  rw [← src.lift_recenter aux one,← src.lift_recenter aux two,eq]

theorem recenter_verts (large : ∀ axis, 7 ≤ target Q axis) {home : src.Cell} {cell : aux.Cell}
    (tag : src.tag home = aux.tag cell) : src.verts home = src.recenter aux ∘ aux.verts cell := by
  funext idx
  have eq : src.liftVertex (src.verts home idx) = aux.liftVertex (aux.verts cell idx) := by
    rw [src.liftVertex_verts,aux.liftVertex_verts,tag]
  exact src.liftVertex_injective large (eq.trans (src.lift_recenter aux ⟨_,eq⟩).symm)

theorem recenter_old_iff (large : ∀ axis, 7 ≤ target Q axis) {prev : Stage Q} (step : Link prev aux)
    {point : aux.V} (hit : point ∈ src.overlap aux) :
    src.liftVertex (src.recenter aux point) ∈ Set.range prev.liftVertex ↔ point ∈ Set.range step.inc := by
  rw [src.lift_recenter aux hit]
  constructor
  · rintro ⟨old,eq⟩
    exact ⟨old,aux.liftVertex_injective large ((step.liftVertex_inc old).trans eq)⟩
  rintro ⟨old,rfl⟩
  exact ⟨old,(step.liftVertex_inc old).symm⟩

def edgeStar (left right : src.V) : Set src.V :=
  {point | ∃ cell : src.Cell, contains cell.val left right ∧ point ∈ Set.range cell.val}

structure Transfers (first last : src.V) (left right : aux.V) : Prop where
  ends : (src.recenter aux left = first ∧ src.recenter aux right = last) ∨
    (src.recenter aux right = first ∧ src.recenter aux left = last)
  cells : ∀ cell : aux.Cell, contains cell.val left right →
    ∃! home : src.Cell, src.tag home = aux.tag cell ∧ contains home.val first last ∧
      src.verts home = src.recenter aux ∘ aux.verts cell
  covered : aux.edgeStar left right ⊆ src.overlap aux
  maps : Set.MapsTo (src.recenter aux) (aux.edgeStar left right) (src.edgeStar first last)
  inj : Set.InjOn (src.recenter aux) (aux.edgeStar left right)

theorem recenter_fiber (large : ∀ axis, 7 ≤ target Q axis) (home : src.Cell) (start : aux.Cell)
    {first last left right : Fin 4}
    (inside : Ball.inner src.ball (src.verts home first) (src.verts home last)) (ne : left ≠ right)
    (same : src.liftedEdge home first last = aux.liftedEdge start left right) :
    src.Transfers aux (src.verts home first) (src.verts home last)
      (aux.verts start left) (aux.verts start right) := by
  have incident := src.inner_incident aux home start inside ne same
  have points (point : aux.V) (hit : point ∈ aux.edgeStar (aux.verts start left) (aux.verts start right)) :
      point ∈ src.overlap aux ∧
        src.recenter aux point ∈ src.edgeStar (src.verts home first) (src.verts home last) := by
    obtain ⟨cell,pair,mem⟩ := hit
    obtain ⟨other,tag,ends,agree⟩ := incident cell pair
    rw [← aux.verts_range] at mem
    obtain ⟨idx,rfl⟩ := mem
    refine ⟨⟨_,agree idx⟩,other,ends,?_⟩
    rw [← src.verts_range]
    exact ⟨idx,congrFun (src.recenter_verts aux large tag) idx⟩
  have sub : aux.edgeStar (aux.verts start left) (aux.verts start right) ⊆ src.overlap aux :=
    fun point hit => (points point hit).1
  refine ⟨?_,?_,sub,fun point hit => (points point hit).2,(src.recenter_injOn aux large).mono sub⟩
  · obtain ⟨other,tag,ends⟩ := src.inner_edge_fiber home inside ne same
    rw [src.recenter_verts aux large tag] at ends
    exact ends
  intro cell hit
  obtain ⟨other,tag,ends,_⟩ := incident cell hit
  exact ⟨other,⟨tag,ends,src.recenter_verts aux large tag⟩,
    fun candidate ok => src.tag_injective large (ok.1.trans tag.symm)⟩

theorem recenter_new (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    {prev : Stage Q} (step : Link prev aux) (home : src.Cell) (start : aux.Cell)
    {first last left right : Fin 4}
    (inside : Ball.inner src.ball (src.verts home first) (src.verts home last)) (ne : left ≠ right)
    (same : src.liftedEdge home first last = aux.liftedEdge start left right)
    {point : aux.V} (hit : point ∈ aux.edgeStar (aux.verts start left) (aux.verts start right))
    (fresh : point ∉ Set.range step.inc) :
    ∃! result : src.V, result ∈ src.edgeStar (src.verts home first) (src.verts home last) ∧
      src.liftVertex result = aux.liftVertex point ∧ src.liftVertex result ∉ Set.range prev.liftVertex := by
  have large := high seven rel
  have move := src.recenter_fiber aux large home start inside ne same
  have covered := move.covered hit
  have eq := src.lift_recenter aux covered
  exact ⟨src.recenter aux point,⟨move.maps hit,eq,
    fun old => fresh ((src.recenter_old_iff aux large step covered).mp old)⟩,
    fun _ ok => src.liftVertex_injective large (ok.2.1.trans eq.symm)⟩

theorem recentered_step (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q)) (home : src.Cell) :
    ∃ (seed dst : Stage Q) (root : seed.Cell) (step : Link seed dst),
      seed.ball.blocks = {root.val} ∧ seed.tag root = src.tag home ∧
      src.verts home = src.recenter dst ∘ step.inc ∘ seed.verts root ∧
      ∀ first last, Ball.inner src.ball (src.verts home first) (src.verts home last) →
        let left := step.inc (seed.verts root first)
        let right := step.inc (seed.verts root last)
        src.Transfers dst (src.verts home first) (src.verts home last) left right ∧
        ∀ point ∈ dst.edgeStar left right,
          src.recenter dst point ∈ Set.range home.val ↔ point ∈ Set.range step.inc := by
  obtain ⟨seed,block,mem,tag,single⟩ := start_single (src.tag home)
  let root : seed.Cell := ⟨block,mem⟩
  have large := high seven rel
  obtain ⟨dst,⟨step⟩⟩ := seed.next large
  have same : dst.tag (step.lift root) = src.tag home := (step.tag_lift root).trans tag
  have corners : src.verts home = src.recenter dst ∘ step.inc ∘ seed.verts root := by
    rw [src.recenter_verts dst large same.symm]
    exact funext fun idx => congrArg (src.recenter dst) (step.verts_lift root idx)
  refine ⟨seed,dst,root,step,single,tag,corners,?_⟩
  intro first last inside
  have ne : first ≠ last := fun eq => inside.1 (congrArg (src.verts home) eq)
  have move := src.recenter_fiber dst large home (step.lift root) inside ne (by rw [liftedEdge,liftedEdge,same])
  rw [step.verts_lift,step.verts_lift] at move
  refine ⟨move,?_⟩
  intro point hit
  have old (idx : Fin 4) : step.inc (seed.verts root idx) ∈ src.overlap dst := by
    refine ⟨src.verts home idx,?_⟩
    rw [← step.verts_lift,src.liftVertex_verts,dst.liftVertex_verts,same]
  rw [← src.verts_range,corners]
  constructor
  · rintro ⟨idx,eq⟩
    exact ⟨_,src.recenter_injOn dst large (old idx) (move.covered hit) eq⟩
  rintro ⟨original,rfl⟩
  obtain ⟨cell,idx,rfl⟩ := seed.corner_exists original
  have eq : cell = root := Subtype.ext (Finset.mem_singleton.mp (single ▸ cell.property))
  subst cell
  exact ⟨idx,rfl⟩

end CFMP7.Combinatorics.StepTower.Stage
