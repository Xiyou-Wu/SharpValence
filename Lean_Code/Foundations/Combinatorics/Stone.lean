import Lean_Code.Foundations.Combinatorics.StepChain
import Lean_Code.Foundations.Geometry.FaceLift

noncomputable section
namespace CFMP7.Combinatorics.StepTower
open Ball Flags Component Finset Filter
open scoped Classical
variable {T : Type} [Fintype T] {Q : Pairing T} {base : T}
attribute [local instance] Stage.finite Stage.live

abbrev Stone (Q : Pairing T) := Sheet Q × Tet ℕ

namespace Stage
variable (src : Stage Q)

def stone (cell : src.Cell) : Stone Q := (src.tag cell,src.code ∘ src.verts cell)

theorem stone_inj : Function.Injective src.stone := by
  intro left right eq
  have same : src.verts left = src.verts right := funext fun idx =>
    src.code.injective (congrFun (congrArg Prod.snd eq) idx)
  apply Subtype.ext
  apply src.ball.once _ left.property _ right.property
  rw [← src.verts_range,← src.verts_range,same]

theorem stone_lift {dst : Stage Q} (link : Link src dst) (cell : src.Cell) :
    dst.stone (link.lift cell) = src.stone cell := by
  refine Prod.ext (link.tag_lift cell) (funext fun idx => ?_)
  simp only [stone,Function.comp_apply,link.verts_lift,link.code]

theorem stone_mem {cell : src.Cell} {point : src.V} :
    src.code point ∈ Set.range (src.stone cell).2 ↔ point ∈ Set.range cell.val := by
  rw [← src.verts_range]
  exact ⟨fun ⟨idx,eq⟩ => ⟨idx,src.code.injective eq⟩,
    fun ⟨idx,eq⟩ => ⟨idx,congrArg src.code eq⟩⟩

theorem only_other {first second third : src.Cell} {side : Fin 4}
    (one : src.Neighbors first second side) (two : src.Neighbors first third side) :
    second = third := by
  obtain ⟨i,j,k,ij,ik,jk,cover⟩ := sides side
  have order (cell : src.Cell) (hit : ∀ idx, idx ≠ side → src.verts first idx ∈ Set.range cell.val) :
      Ball.oriented cell.val (src.verts first i) (src.verts first j) (src.verts first k) ∨
      Ball.oriented cell.val (src.verts first j) (src.verts first i) (src.verts first k) :=
    Winding.face_order ((src.simple first).ne ij) ((src.simple first).ne ik)
      ((src.simple first).ne jk) ⟨hit i ((cover _).mpr (by simp)),hit j ((cover _).mpr (by simp))⟩
      (hit k ((cover _).mpr (by simp)))
  have exclude {a b : src.Cell} (ne : a ≠ b) := src.ok.2.2.1 _ a.property _ b.property
    (fun eq => ne (Subtype.ext eq))
  by_contra diff
  rcases order first (fun idx _ => src.verts_mem first idx) with pos|neg
  · exact exclude diff _ _ _ ((order second one.2).resolve_left (exclude one.1 _ _ _ pos))
      ((order third two.2).resolve_left (exclude two.1 _ _ _ pos))
  exact exclude diff _ _ _ ((order second one.2).resolve_right (exclude one.1 _ _ _ neg))
    ((order third two.2).resolve_right (exclude two.1 _ _ _ neg))

end Stage

namespace Chain
variable (seq : Chain Q base)

abbrev Rock := {stone : Stone Q // ∃ n, stone ∈ Set.range (seq.stage n).stone}

def rock (n : ℕ) (cell : (seq.stage n).Cell) : seq.Rock :=
  ⟨_,n,cell,rfl⟩

theorem rock_inj (n : ℕ) : Function.Injective (seq.rock n) :=
  fun _ _ eq => (seq.stage n).stone_inj (congrArg Subtype.val eq)

theorem rock_lift (n : ℕ) (cell : (seq.stage n).Cell) :
    seq.rock (n+1) ((seq.step n).lift cell) = seq.rock n cell :=
  Subtype.ext ((seq.stage n).stone_lift (seq.step n) cell)

theorem eventually (block : seq.Rock) : ∀ᶠ n in atTop, block ∈ Set.range (seq.rock n) := by
  obtain ⟨n,first,eq⟩ := block.property
  have mono : Monotone (fun idx => Set.range (seq.rock idx)) := by
    apply monotone_nat_of_le_succ
    rintro idx _ ⟨cell,rfl⟩
    exact ⟨_,seq.rock_lift idx cell⟩
  exact (eventually_ge_atTop n).mono fun _ le => mono le ⟨first,Subtype.ext eq⟩

def Touch (left right : seq.Rock) (side : Fin 4) :=
  left ≠ right ∧ ∀ idx, idx ≠ side → left.val.2 idx ∈ Set.range right.val.2

theorem touch_iff {n : ℕ} {cell other : (seq.stage n).Cell} {side : Fin 4} :
    seq.Touch (seq.rock n cell) (seq.rock n other) side ↔ (seq.stage n).Neighbors cell other side := by
  unfold Touch Stage.Neighbors
  rw [(seq.rock_inj n).ne_iff]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => (seq.stage n).stone_mem

theorem touch_unique {left first second : seq.Rock} {side : Fin 4}
    (one : seq.Touch left first side) (two : seq.Touch left second side) : first = second := by
  obtain ⟨n,⟨cell,rfl⟩,⟨a,rfl⟩,b,rfl⟩ := ((seq.eventually left).and
    ((seq.eventually first).and (seq.eventually second))).exists
  exact congrArg _ ((seq.stage n).only_other (seq.touch_iff.mp one) (seq.touch_iff.mp two))

theorem touch_exists (left : seq.Rock) (side : Fin 4) : ∃ right, seq.Touch left right side := by
  obtain ⟨n,cell,rfl⟩ := (seq.eventually left).exists
  obtain ⟨other,hn⟩ := (seq.step n).adjacent cell side
  rw [← seq.rock_lift n cell]
  exact ⟨_,seq.touch_iff.mpr hn⟩

def label (block : seq.Rock) := block.val.1

def project (face : Face seq.Rock) : Face (Sheet Q) := Prod.map seq.label id face

theorem matching {left right : seq.Rock} {side : Fin 4} (hit : seq.Touch left right side) :
    ((restricted Q).mate (seq.label left,side)).1 = seq.label right ∧
    ∀ idx, idx ≠ side → left.val.2 idx =
      right.val.2 (Glue.transport (restricted Q) (seq.label left,side) idx) := by
  obtain ⟨n,⟨cell,rfl⟩,other,rfl⟩ := ((seq.eventually left).and (seq.eventually right)).exists
  obtain ⟨he,hv⟩ := (seq.stage n).across (seq.touch_iff.mp hit)
  exact ⟨he,fun idx ne => congrArg (seq.stage n).code (hv idx ne)⟩

def mate (face : Face seq.Rock) : Face seq.Rock :=
  ⟨(seq.touch_exists face.1 face.2).choose,((restricted Q).mate (seq.project face)).2⟩

theorem contact (face : Face seq.Rock) : seq.Touch face.1 (seq.mate face).1 face.2 :=
  (seq.touch_exists face.1 face.2).choose_spec

theorem mate_project (face : Face seq.Rock) :
    seq.project (seq.mate face) = (restricted Q).mate (seq.project face) :=
  Prod.ext (seq.matching (seq.contact face)).1.symm rfl

theorem twice (face : Face seq.Rock) : seq.mate (seq.mate face) = face := by
  refine Prod.ext (seq.touch_unique (seq.contact _) ?_) ?_
  · refine ⟨(seq.contact face).1.symm,fun idx ne => ?_⟩
    let trans := Glue.transport (restricted Q) (seq.project face)
    obtain ⟨pos,rfl⟩ := trans.surjective idx
    have diff : pos ≠ face.2 := fun he => ne (he ▸ Glue.transport_missed _ (seq.project face))
    exact ⟨_,(seq.matching (seq.contact face)).2 pos diff⟩
  change ((restricted Q).mate (seq.project (seq.mate face))).2 = _
  rw [seq.mate_project,(restricted Q).twice]
  rfl

def pairing : Pairing seq.Rock where
  mate := seq.mate
  twice := seq.twice
  different face he := (seq.contact face).1 (congrArg Prod.fst he.symm)
  perm face := (restricted Q).perm (seq.project face)
  inverse face idx := by rw [seq.mate_project]; exact (restricted Q).inverse _ _
  reverses face := (restricted Q).reverses (seq.project face)

def sheets : Marking seq.pairing (restricted Q) where
  label := seq.label
  mate := seq.mate_project
  perm _ := rfl

def down : Marking seq.pairing Q where
  label block := (Component.mark Q).label (seq.label block)
  mate face := (congrArg (Prod.map (Component.mark Q).label id) (seq.mate_project face)).trans
    ((Component.mark Q).mate _)
  perm face := (Component.mark Q).perm (seq.project face)

end Chain
end CFMP7.Combinatorics.StepTower
