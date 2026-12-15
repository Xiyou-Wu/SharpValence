import Lean_Code.Foundations.Assembly.ActualTower
import Lean_Code.Foundations.Assembly.BackcheckWalls

noncomputable section
namespace CFMP7.Assembly.Backcheck
open Combinatorics Combinatorics.Growing Combinatorics.Component
open Descent.Rigidity Descent.Rigidity.WallStep Spec Filter
open Realization (Idx)
open scoped Classical Topology

variable {T : Type} [Fintype T] [Nonempty T] {P : Realization.Pairing T} {Q : Flags.Pairing T}
  {rel : Relabel P (Glue.pairing Q)} {lengths : E Q → ℝ} {base : T}

theorem branch (tower : Growing rel) (seven : Seven P) (limit : (canonical Q rel).up.LimitData lengths)
    (root : Members Q base) {normal : ↥(Labels rel base) → V4} {tiles : Members Q base → Tile normal}
    (normals : WallNormals normal) (sep : SeparateTiles tiles)
    (labels : ∀ cell, (tiles cell).label = label rel cell)
    (reads : ∀ cell, Frame.slots (tiles cell).A = Limits.X lengths ∘ (canonical Q rel).up.slot cell.val) :
    (∀ move first last, lorentz (normal (permLabels rel move base first))
      (normal (permLabels rel move base last)) = lorentz (normal first) (normal last)) ∧
    ∀ (cell : Members Q base) (first last : Idx), first ≠ last →
      lorentz (normal (label rel cell last)) (normal (label rel cell first)) =
        -Limits.X lengths ((canonical Q rel).up.slot cell.val (Glue.index first last)) := by
  have product (cell : Members Q base) (first last : Idx) (diff : first ≠ last) :
      lorentz (normal (label rel cell last)) (normal (label rel cell first)) =
        -Limits.X lengths ((canonical Q rel).up.slot cell.val (Glue.index first last)) := by
    let pair : Fin 2 → ↥(Labels rel base) := ![label rel cell first,label rel cell last]
    have read : (canonical Q rel).up.ReadsPair lengths normal
        ((canonical Q rel).up.slot cell.val (Glue.index first last)) pair := by
      refine ⟨cell.val,(tiles cell).A,(tiles cell).F,first,last,diff,rfl,reads cell,(tiles cell).gram,?_,?_⟩
      · rw [← (tiles cell).col first,labels]; rfl
      · rw [← (tiles cell).col last,labels]; rfl
    exact read.product
  refine ⟨?_,product⟩
  have different : label rel root 1 ≠ label rel root 0 := by
    intro same
    have eq := product root 0 1 (by decide)
    rw [same,normals.1] at eq
    linarith [limit.2.1 ((canonical Q rel).up.slot root.val (Glue.index 0 1))]
  have dom := wall_domain normals.1 normals.boundary.1 normals.boundary.2 different
  have walls : Walls (wallRegion normal) normal := ⟨dom.closed,dom.inside,normals.1,
    normals.frontier,normals.boundary.1,fun index _ mem => mem index⟩
  have paired : PairedTiles tiles := by
    intro cell side
    obtain ⟨neighbor,reorder,ne,agree⟩ := tower.paired cell side
    exact ⟨neighbor,reorder,ne,fun corner diff => by rw [labels,labels,agree corner diff]⟩
  letI : Nonempty (Members Q base) := ⟨root⟩
  obtain ⟨radius,greater,_,bounded⟩ := Lifts.compact_lift_shapes seven limit
  have shapes (cell : Members Q base) : Frame.slots (tiles cell).A ∈ Frame.shapeSet radius := by
    rw [reads]; exact (bounded _).1
  have ordinary (cell : Members Q base) := ordinary_of_shape (shapes cell)
  have finite := tile_locallyFinite normals tiles sep.distinct (sub_pos.mpr greater)
    (fun cell => bounded_of_shape (shapes cell))
  let tiling : Tiling normal (Members Q base) :=
    ⟨normals,tiles,sep.distinct,cover_tiles (across_of_paired ordinary paired sep) normals finite⟩
  have covers : (canonical Q rel).up.Covers lengths (wallRegion normal) normal := by
    intro point mem
    obtain ⟨cell,coord,rfl⟩ := tiling.cover point mem
    exact ⟨cell.val,_,coord,_,_,reads cell,(tiles cell).gram,(tiles cell).col,rfl⟩
  have null := Lifts.null_of_lifted seven limit dom.convex walls.unit walls.inc walls.out walls.disjoint covers
  intro move
  let send := permMembers move base
  let perm := permLabels rel move base
  have action (cell : Members Q base) (corner : Idx) :
      (tiles (send cell)).label corner = perm ((tiles cell).label corner) := by
    rw [labels,labels]; exact label_perm rel move cell corner
  have compatible := tiling.preserves_of_paired send perm ordinary paired sep finite action
  obtain ⟨_,_,forward,back,onto,left⟩ := tiling.maps send compatible
  obtain ⟨_,lower,front,rear⟩ := tiling.bounds send greater shapes forward back
  exact all_products walls normals dom.convex null onto lower
    (lipschitz_of_local lower (Set.image_subset_iff.mp onto.subset) left front.local rear.local)
    (tiling.map_planes send perm action forward)

theorem synchronized (seven : Seven P) (rel : Relabel P (Glue.pairing Q))
    (bounds : ∀ index base, ∃ point, Ball.Controlled (Actual.raw seven rel index base).ball point) :
    let tower := Actual.tower seven rel
    let up := (canonical Q rel).up
    ∃ (points : ∀ index base, (tower.w index base).l.Rep)
      (controlled : ∀ index base, Ball.Controlled (tower.w index base).l.ball (points index base).val)
      (lengths : E Q → ℝ) (limit : (canonical Q rel).up.LimitData lengths)
      (sample refineSeq : ℕ → ℕ) (mono : StrictMono sample)
      (tends : Tendsto ((fun index => tower.lengths index (points index)) ∘ sample) atTop (𝓝 lengths)),
      (∀ index base, Ball.Controlled (Actual.raw seven rel index base).ball (points index base).val) ∧
      StrictMono refineSeq ∧
      Tendsto ((fun index => tower.lengths index (points index)) ∘ (sample ∘ refineSeq)) atTop (𝓝 lengths) ∧
      (∀ move edge, lengths (up.act move edge) = lengths edge) ∧
      ∃ lower : Spec.Edge P → ℝ, Closed P (Limits.X lower) ∧
      (∀ edge, lower (up.proj edge) = lengths edge) ∧
      (∀ other : Spec.Edge P → ℝ, (∀ edge, other (up.proj edge) = lengths edge) → other = lower) ∧
      (∀ sheet slot, lower (Spec.read P (up.block sheet,slot)) = lengths (up.slot sheet slot)) ∧
      ∀ base (root : Members Q base),
        let data := tower.stages points base limit mono tends (fun index => tower.fullFaces index base)
          (fun index => Actual.shell seven rel index base)
          (fun index cell mem => ((controlled index base).2.1 cell mem).1)
        ∃ normal : ↥(Labels rel base) → V4, WallNormals normal ∧
          (∀ wall, Tendsto (fun index => data.rebased root (refineSeq index) wall) atTop (𝓝 (normal wall))) ∧
          (∀ move first last, lorentz (normal (permLabels rel move base first))
            (normal (permLabels rel move base last)) = lorentz (normal first) (normal last)) ∧
          ∀ (cell : Members Q base) (first last : Idx), first ≠ last →
            lorentz (normal (label rel cell last)) (normal (label rel cell first)) =
              -Limits.X lower (Spec.read P (up.block cell.val,Glue.index first last)) := by
  let tower := Actual.tower seven rel
  let up := (canonical Q rel).up
  letI := (canonical Q rel).count
  letI := Marking.countable_edges (canonical Q rel).R
  choose rawPoint rawBound using bounds
  have controlled (index : ℕ) (base : T) :
      Ball.Controlled (tower.w index base).l.ball (rawPoint index base) :=
    ((Actual.raw seven rel index base).layout rel).controlled (rawBound index base)
  let points (index : ℕ) (base : T) : (tower.w index base).l.Rep :=
    ⟨rawPoint index base,(controlled index base).1⟩
  have stages := (canonical Q rel).up.stages_of_chosen tower.exhaustion points controlled tower.sectors_full
  obtain ⟨lengths,limit,sample,mono,tends⟩ := (canonical Q rel).up.limit_data seven stages
  obtain ⟨refineSeq,strict,retained,develop⟩ := tower.common_development points limit mono tends
    (Actual.shell seven rel) (fun index base cell mem => ((controlled index base).2.1 cell mem).1)
  choose normal tiles conv normals sep labels reads using develop
  have fixed (base : T) (root : Members Q base) := branch tower seven limit root
    (normals base root) (sep base root) (labels base root) (reads base root)
  have invariant (move : Move Q) (edge : E Q) : lengths (up.act move edge) = lengths edge := by
    obtain ⟨cell,first,last,ne,source⟩ := slot_exists rel edge
    obtain ⟨preserve,product⟩ := fixed (component edge) cell
    have eq := preserve move (label rel cell last) (label rel cell first)
    rw [← label_perm,← label_perm,product _ _ _ ne,product _ _ _ ne,neg_inj] at eq
    have sent : up.slot (permMembers move (component edge) cell).val (Glue.index first last) =
        up.act move edge := (slot_perm rel move cell _).trans (congrArg (act Q move).projEdge source)
    change up.slot cell.val (Glue.index first last) = edge at source
    rw [sent,source,Limits.X,Limits.X] at eq
    exact (Hyperbolic.invCosh_cosh (limit.1 _).1.le).symm.trans
      ((congrArg Hyperbolic.invCosh eq).trans (Hyperbolic.invCosh_cosh (limit.1 _).1.le))
  obtain ⟨lower,descends,unique⟩ := Descent.length_descent up.proj up.onto up.act up.trans lengths invariant
  have slotRead (sheet : Sheet Q) (slot : Fin 6) :
      lower (Spec.read P (up.block sheet,slot)) = lengths (up.slot sheet slot) := by
    rw [← up.reads,descends]
  refine ⟨points,controlled,lengths,limit,sample,refineSeq,mono,tends,rawBound,strict,retained,invariant,
    lower,up.closed_of_limit limit descends,descends,unique,slotRead,?_⟩
  intro base root
  refine ⟨normal base root,normals base root,conv base root,(fixed base root).1,?_⟩
  intro cell first last ne
  rw [(fixed base root).2 cell first last ne,Limits.X,Limits.X,slotRead]

end CFMP7.Assembly.Backcheck
