import Lean_Code.Foundations.Combinatorics.StoneGallery

noncomputable section
namespace CFMP7.Combinatorics.StepTower
open Ball Flags Component Winding.Relative
open scoped Classical
variable {T : Type} [Fintype T] {Q : Pairing T} {P : Realization.Pairing T}
attribute [local instance] Stage.finite Stage.live

namespace Stage
variable (src : Stage Q)

theorem corner_exists (point : src.V) : ∃ cell : src.Cell, ∃ idx, src.verts cell idx = point := by
  obtain ⟨block,mem,hit⟩ := src.used point
  exact ⟨⟨block,mem⟩,_,src.verts_num _ hit⟩

private def readCorner (block : Tet src.V) (point : src.V) : Vertex (restricted Q) :=
  vertexOf (restricted Q) (src.paint.dye block).tag ((src.paint.dye block).num point)

private theorem read_adj {point : src.V} {first second : Tet src.V}
    (adj : Adj src.ball point first second) :
    src.readCorner first point = src.readCorner second point := by
  obtain ⟨left,right,mid,last,one,two⟩ := adj
  have ne : first ≠ second := by
    rintro rfl
    exact no_reverse (src.ball.simple _ left) one two
  obtain ⟨⟨hm,hp⟩,hl⟩ := orient_triple two
  obtain ⟨side,other,mate,agree⟩ := src.paint.across first left second right ne point mid last
    (oriented_face left one) (orient_triple one) ⟨⟨hp,hm⟩,hl⟩
  obtain ⟨miss,eq⟩ := agree point (by simp)
  unfold readCorner
  rw [eq,← show ((restricted Q).mate ((src.paint.dye first).tag,side)).1 =
    (src.paint.dye second).tag from congrArg Prod.fst mate]
  exact Quot.sound (.face ((src.paint.dye first).tag,side) _ miss)

def liftVertex (point : src.V) : Vertex (restricted Q) :=
  src.readCorner (src.used point).choose point

theorem liftVertex_verts (cell : src.Cell) (idx : Fin 4) :
    src.liftVertex (src.verts cell idx) = vertexOf (restricted Q) (src.tag cell) idx := by
  let point := src.verts cell idx
  have start := (src.used point).choose_spec
  have path := star_paths src.shell src.ok.2.2.1 point _ _ start.1 cell.property start.2
    (src.verts_mem cell idx)
  have walk (block) (steps : Relation.ReflTransGen (Adj src.ball point)
      (src.used point).choose block) : src.liftVertex point = src.readCorner block point := by
    induction steps with
    | refl => rfl
    | tail _ adj prev => exact prev.trans (src.read_adj adj)
  change src.liftVertex point = _
  rw [walk _ path]
  exact congrArg (vertexOf (restricted Q) (src.tag cell)) (src.num_verts cell idx)

private theorem extend_gallery (large : ∀ axis, 7 ≤ target Q axis)
    {first last : Sheet Q} (seen : first ∈ src.seen) (path : Gallery (restricted Q) first last) :
    ∃ dst : Stage Q, last ∈ dst.seen ∧ Set.range src.stone ⊆ Set.range dst.stone := by
  induction path with
  | start => exact ⟨src,seen,Set.Subset.rfl⟩
  | step _ side prev =>
    obtain ⟨mid,hit,sub⟩ := prev
    obtain ⟨dst,⟨link⟩⟩ := mid.next large
    refine ⟨dst,link.add hit side,sub.trans ?_⟩
    rintro _ ⟨cell,rfl⟩
    exact ⟨_,mid.stone_lift link cell⟩

theorem anchored_extension (large : ∀ axis, 7 ≤ target Q axis) :
    ∃ (base : T) (seq : Chain Q base), Set.range src.stone ⊆ Set.range (seq.stage 0).stone := by
  obtain ⟨cell,_⟩ := src.corner_exists (Classical.arbitrary src.V)
  let base := (Component.mark Q).label (src.tag cell)
  obtain ⟨sheet,path,seed⟩ := (Gallery.anchored Q base).symm.lift (Component.mark Q)
    (u := src.tag cell)
  obtain ⟨first,⟨root,eq⟩,sub⟩ := src.extend_gallery large ⟨cell,rfl⟩ path
  let stage : ℕ → Stage Q := Nat.rec first (fun _ prev => (prev.next large).choose)
  refine ⟨base,⟨stage,root,(congrArg (Component.mark Q).label eq).trans seed,?_⟩,sub⟩
  exact fun index => Classical.choice ((stage index).next large).choose_spec

end Stage

namespace Chain
variable {base : T} (seq : Chain Q base)

private def carries (code : ℕ) (corner : Sheet Q × Fin 4) :=
  ∃ block : seq.Rock, seq.label block = corner.1 ∧ block.val.2 corner.2 = code

private theorem carries_across (code : ℕ) (side : Face (Sheet Q)) (idx : Fin 4)
    (miss : idx ≠ side.2) (hit : seq.carries code (side.1,idx)) :
    seq.carries code (((restricted Q).mate side).1,Glue.transport (restricted Q) side idx) := by
  obtain ⟨sheet,skip⟩ := side
  obtain ⟨block,tag,point⟩ := hit
  change seq.label block = sheet at tag
  subst sheet
  have matchFace := seq.matching (seq.contact (block,skip))
  exact ⟨_,matchFace.1.symm,(matchFace.2 idx miss).symm.trans point⟩

private theorem carries_sound (code : ℕ) (first second) (step : AtFace (restricted Q) first second) :
    seq.carries code first = seq.carries code second := by
  cases step with
  | face side idx miss =>
    refine propext ⟨seq.carries_across code side idx miss,fun hit => ?_⟩
    have ne := (Glue.transport (restricted Q) side).injective.ne miss
    rw [Glue.transport_missed] at ne
    have back := seq.carries_across code _ _ ne hit
    rwa [Glue.transport_inv,(restricted Q).twice,Equiv.symm_apply_apply] at back

theorem vertex_code (left right : seq.Rock) (first last : Fin 4)
    (eq : vertexOf (restricted Q) (seq.label left) first =
      vertexOf (restricted Q) (seq.label right) last) : left.val.2 first = right.val.2 last := by
  let code := left.val.2 first
  have same : seq.carries code (seq.label left,first) = seq.carries code (seq.label right,last) :=
    congrArg (Quot.lift (seq.carries code) (seq.carries_sound code)) eq
  obtain ⟨block,tag,point⟩ := same.mp ⟨left,rfl,rfl⟩
  have unique : block = right := by
    obtain ⟨level,⟨one,rfl⟩,two,rfl⟩ := ((seq.eventually block).and (seq.eventually right)).exists
    exact congrArg (seq.rock level) (seq.tag_injective level tag)
  subst block
  exact point.symm

end Chain

namespace Stage
variable (src : Stage Q)

theorem liftVertex_injective (large : ∀ axis, 7 ≤ target Q axis) : Function.Injective src.liftVertex := by
  obtain ⟨base,seq,sub⟩ := src.anchored_extension large
  let embed (cell : src.Cell) : seq.Rock := ⟨src.stone cell,0,sub ⟨cell,rfl⟩⟩
  intro left right eq
  obtain ⟨one,first,rfl⟩ := src.corner_exists left
  obtain ⟨two,last,rfl⟩ := src.corner_exists right
  rw [src.liftVertex_verts,src.liftVertex_verts] at eq
  exact src.code.injective (seq.vertex_code (embed one) (embed two) first last eq)

def vertexEmbedding (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q)) :
    src.V ↪ Vertex (restricted Q) := ⟨src.liftVertex,src.liftVertex_injective (high seven rel)⟩

theorem exists_vertexEmbedding (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q)) :
    ∃ emb : src.V ↪ Vertex (restricted Q), ∀ cell idx,
      emb (src.verts cell idx) = vertexOf (restricted Q) (src.tag cell) idx :=
  ⟨src.vertexEmbedding seven rel,src.liftVertex_verts⟩

theorem tag_injective (large : ∀ axis, 7 ≤ target Q axis) : Function.Injective src.tag := by
  intro left right eq
  have same : src.verts left = src.verts right := by
    funext idx
    apply src.liftVertex_injective large
    rw [src.liftVertex_verts,src.liftVertex_verts,eq]
  apply Subtype.ext
  apply src.ball.once _ left.property _ right.property
  rw [← src.verts_range,← src.verts_range,same]

end Stage
end CFMP7.Combinatorics.StepTower
