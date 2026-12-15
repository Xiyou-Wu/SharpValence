import Lean_Code.Foundations.Combinatorics.StoneGallery
import Lean_Code.Foundations.Combinatorics.StepWindow
import Lean_Code.Foundations.Geometry.FaceLiftPair

noncomputable section
namespace CFMP7.Combinatorics
open Assembly Component Filter Flags
open scoped Classical Topology

variable {T : Type} [Fintype T] {Q : Pairing T} {P : Realization.Pairing T}
  {rel : Relabel P (Glue.pairing Q)}

namespace StepTower
namespace Chain
variable {base : T} (seq : Chain Q base)

theorem rockLabel_injective : Function.Injective seq.label := by
  intro left right eq
  obtain ⟨stage,⟨first,rfl⟩,second,rfl⟩ := ((seq.eventually left).and (seq.eventually right)).exists
  exact congrArg (seq.rock stage) (seq.tag_injective stage eq)

theorem rock_anchor (block : seq.Rock) : Growing.idx (seq.label block) = Gallery.anchor Q base := by
  have reach : Gallery seq.pairing block (seq.rock 0 seq.root) := by
    obtain ⟨stage,⟨first,one⟩,second,two⟩ :=
      ((seq.eventually block).and (seq.eventually (seq.rock 0 seq.root))).exists
    rw [← one,← two]
    exact seq.connected stage first second
  have seed : seq.down.label (seq.rock 0 seq.root) = Gallery.anchor Q base := seq.seed
  exact ((reach.map seq.down).same).trans
    ((congrArg (Gallery.anchor Q) seed).trans (Gallery.anchored Q base).same)

def rockEquiv : seq.Rock ≃ Growing.Members Q (Gallery.anchor Q base) := by
  refine Equiv.ofBijective (fun block => ⟨seq.label block,seq.rock_anchor block⟩) ⟨?_,?_⟩
  · exact fun _ _ eq => seq.rockLabel_injective (congrArg Subtype.val eq)
  intro member
  have path : Gallery (restricted Q) (seq.sheets.label (seq.rock 0 seq.root)) member.val := by
    apply connected_over
    change Gallery Q ((Component.mark Q).label ((seq.stage 0).tag seq.root))
      ((Component.mark Q).label member.val)
    have anchored : Gallery Q (Growing.idx member.val) ((Component.mark Q).label member.val) :=
      Gallery.anchored Q _
    rw [member.property] at anchored
    rw [seq.seed]
    exact anchored
  obtain ⟨block,_,eq⟩ := path.lift seq.sheets
  exact ⟨block,Subtype.ext eq⟩

theorem neighbors_iff {stage : ℕ} (first second : (seq.stage stage).Cell) (side : Fin 4) :
    (seq.stage stage).Neighbors first second side ↔
      ((restricted Q).mate ((seq.stage stage).tag first,side)).1 = (seq.stage stage).tag second := by
  refine ⟨fun near => ((seq.stage stage).across near).1,fun eq => seq.touch_iff.mp ?_⟩
  have touch := seq.contact (seq.rock stage first,side)
  have same : (seq.mate (seq.rock stage first,side)).1 = seq.rock stage second :=
    seq.rockLabel_injective ((seq.matching touch).1.symm.trans eq)
  rw [← same]
  exact touch

theorem eventually_seen_iff (sheet : Sheet Q) : ∀ᶠ stage in atTop,
    sheet ∈ (seq.stage stage).seen ↔ Growing.idx sheet = Gallery.anchor Q base := by
  by_cases hit : Growing.idx sheet = Gallery.anchor Q base
  · obtain ⟨block,eq⟩ := seq.rockEquiv.surjective ⟨sheet,hit⟩
    have tag : seq.label block = sheet := congrArg Subtype.val eq
    filter_upwards [seq.eventually block] with stage member
    obtain ⟨cell,rfl⟩ := member
    exact iff_of_true ⟨cell,tag⟩ hit
  refine Eventually.of_forall fun stage => ⟨?_,fun eq => (hit eq).elim⟩
  rintro ⟨cell,rfl⟩
  exact seq.rock_anchor (seq.rock stage cell)

end Chain

theorem common_coverage (rel : Relabel P (Glue.pairing Q)) (seq : ∀ base, Chain Q base)
    (patch : Finset (Sheet Q)) (axes : Finset (Growing.E Q))
    {sample : ℕ → ℕ} (cofinal : Tendsto sample atTop atTop) :
    let tower := growing rel seq (fun base => (seq base).tag_injective)
    ∀ᶠ index in atTop,
      (∀ base, ∀ sheet ∈ patch, sheet ∈ (tower.w (sample index) base).seen ↔
        Growing.idx sheet = Gallery.anchor Q base) ∧
      ∀ axis ∈ axes,
        let win := tower.w (sample index) (Growing.component axis)
        Ball.inner win.l.ball (win.a (Marking.start axis)) (win.b (Marking.start axis)) ∧
        ∀ flag, edge (restricted Q) flag = axis → flag.1.1 ∈ win.seen ∧
          ∀ side, ((restricted Q).mate (flag.1.1,side)).1 ∈ win.seen := by
  let tower := growing rel seq (fun base => (seq base).tag_injective)
  have sheets : ∀ᶠ stage in atTop, ∀ base, ∀ sheet : ↥patch,
      sheet.val ∈ (tower.w stage base).seen ↔ Growing.idx sheet.val = Gallery.anchor Q base :=
    eventually_all.mpr fun base => eventually_all.mpr fun sheet =>
      (seq base).eventually_seen_iff sheet.val
  have stars := eventually_all.mpr fun axis : ↥axes =>
    (tower.internal axis.val).and (tower.full axis.val)
  filter_upwards [cofinal.eventually sheets,cofinal.eventually stars] with index present full
  exact ⟨fun base sheet mem => present base ⟨sheet,mem⟩,fun axis mem => full ⟨axis,mem⟩⟩

end StepTower

namespace Growing
open Frame.Develop Descent.Rigidity
open Realization (Idx)

variable {length : E Q → ℝ} {sample : ℕ → ℕ}

private theorem sync_normals (limit : (canonical Q rel).up.LimitData length)
    (data : ∀ base : T, Stages (label rel (b := base)) (shape limit)) :
    ∃ refineSeq : ℕ → ℕ, StrictMono refineSeq ∧ ∀ base (root : Members Q base),
      ∃ normal : ↥(Labels rel base) → Spec.V4, ∀ point,
        Tendsto (fun index => (data base).rebased root (refineSeq index) point)
          atTop (𝓝 (normal point)) := by
  letI := Component.countable Q
  let Key := Σ base : T, Members Q base × ↥(Labels rel base)
  let value (index : ℕ) (key : Key) := (data key.1).rebased key.2.1 index key.2.2
  have small (key : Key) : ∃ bound : ℝ, 0 < bound ∧
      ∀ᶠ index in atTop, value index key 0 ≤ bound := by
    obtain ⟨_,first,second⟩ := (data key.1).boost_bounds key.2.1
    exact ((data key.1).layout key.2.1).all_small key.2.1 first second key.2.2
  choose bound pos upper using small
  let coords (index : ℕ) (entry : Key × Idx) := value index entry.1 entry.2
  obtain ⟨result,_,refineSeq,mono,tends⟩ := Limits.diagonal coords
    (fun entry => -(bound entry.1 + 1)) (fun entry => bound entry.1 + 1)
    (fun entry => by linarith [pos entry.1]) (by
      rintro ⟨key,corner⟩
      have layout := (data key.1).layout key.2.1
      filter_upwards [layout.unit key.2.2,layout.nonneg key.2.2,upper key] with index unit nonneg le
      exact ⟨(boxed unit nonneg le).1 corner,(boxed unit nonneg le).2 corner⟩)
  exact ⟨refineSeq,mono,fun base root => ⟨fun point corner => result (⟨base,root,point⟩,corner),
    fun point => tendsto_pi_nhds.mpr fun corner => tendsto_pi_nhds.mp tends (⟨base,root,point⟩,corner)⟩⟩

theorem common_development (tower : Growing rel) (points : ∀ stage base, (tower.w stage base).l.Rep)
    (limit : (canonical Q rel).up.LimitData length) (mono : StrictMono sample)
    (tends : Tendsto ((fun stage => tower.lengths stage (points stage)) ∘ sample) atTop (𝓝 length))
    (shell : ∀ stage base, Shellable (tower.w stage base).l.ball)
    (positive : ∀ stage base cell, cell ∈ (tower.w stage base).l.ball.blocks →
      0 < Ball.A (points stage base).val cell) :
    ∃ refineSeq : ℕ → ℕ, StrictMono refineSeq ∧
      Tendsto ((fun stage => tower.lengths stage (points stage)) ∘ (sample ∘ refineSeq))
        atTop (𝓝 length) ∧
      ∀ base (root : Members Q base),
        let data := tower.stages points base limit mono tends (fun stage => tower.fullFaces stage base)
          (fun stage => shell stage base) (fun stage => positive stage base)
        ∃ (normal : ↥(Labels rel base) → Spec.V4) (tiles : Members Q base → Tile normal),
          (∀ point, Tendsto (fun index => data.rebased root (refineSeq index) point)
            atTop (𝓝 (normal point))) ∧
          WallNormals normal ∧ SeparateTiles tiles ∧ (∀ block, (tiles block).label = label rel block) ∧
          ∀ block, Frame.slots (tiles block).A = Limits.X length ∘ (canonical Q rel).up.slot block.val := by
  let data := fun base => tower.stages points base limit mono tends (fun stage => tower.fullFaces stage base)
    (fun stage => shell stage base) (fun stage => positive stage base)
  obtain ⟨refineSeq,strict,all⟩ := sync_normals limit data
  refine ⟨refineSeq,strict,tends.comp strict.tendsto_atTop,?_⟩
  intro base root
  obtain ⟨normal,converge⟩ := all base root
  have layout := (data base).layout root
  obtain ⟨unit,nonneg,gap,gram⟩ := layout.limits strict converge
  refine ⟨normal,tile (label rel) (shape limit) normal gram,converge,walls unit nonneg gap ?_,
    layout.sep_limit (shape_ordinary limit) strict converge,fun _ => rfl,shape_slots limit⟩
  intro point
  obtain ⟨block,corner,rfl⟩ := layout.onto point
  obtain ⟨other,ne⟩ := (by decide : ∀ corner : Idx, ∃ other, corner ≠ other) corner
  exact ⟨label rel block other,(gram block corner other).trans_lt ((shape limit block).off _ _ ne)⟩

end Growing
end CFMP7.Combinatorics
