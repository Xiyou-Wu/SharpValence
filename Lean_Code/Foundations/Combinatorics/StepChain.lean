import Lean_Code.Foundations.Combinatorics.StepPaint

noncomputable section
namespace CFMP7.Combinatorics.StepTower
open Ball Flags Component Winding.Relative
open scoped Classical
variable {T : Type} [Fintype T] {Q : Pairing T} {P : Realization.Pairing T}

attribute [local instance] Stage.finite Stage.live

namespace Stage
variable (src : Stage Q)

abbrev Cell := ↥src.ball.blocks
def tag (cell : src.Cell) := (src.paint.dye cell.val).tag
def num (cell : src.Cell) := (src.paint.dye cell.val).num

def numbering (cell : src.Cell) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (src.num cell ∘ cell.val) (Finite.injective_iff_bijective.mp (by
    intro left right he
    exact src.ball.simple _ cell.property (src.paint.inj _ cell.property
      ⟨left,rfl⟩ ⟨right,rfl⟩ he)))

def verts (cell : src.Cell) : Tet src.V := cell.val ∘ (src.numbering cell).symm

theorem verts_range (cell : src.Cell) : Set.range (src.verts cell) = Set.range cell.val :=
  (src.numbering cell).symm.surjective.range_comp _

theorem simple (cell : src.Cell) : Function.Injective (src.verts cell) :=
  (src.ball.simple _ cell.property).comp (src.numbering cell).symm.injective

theorem num_verts (cell : src.Cell) (idx : Fin 4) : src.num cell (src.verts cell idx) = idx :=
  (src.numbering cell).apply_symm_apply idx

theorem verts_num (cell : src.Cell) {point : src.V} (hp : point ∈ Set.range cell.val) :
    src.verts cell (src.num cell point) = point := by
  obtain ⟨idx,rfl⟩ := hp
  exact congrArg cell.val ((src.numbering cell).symm_apply_apply idx)

theorem verts_mem (cell : src.Cell) (idx : Fin 4) : src.verts cell idx ∈ Set.range cell.val :=
  ⟨_,rfl⟩

theorem sameEdge (left right : src.Cell) (aa bb cc dd : Fin 4) (ne : aa ≠ bb)
    (one : src.verts left aa = src.verts right cc) (two : src.verts left bb = src.verts right dd) :
    Glue.lookup (edge (restricted Q)) (src.tag left) aa bb =
      Glue.lookup (edge (restricted Q)) (src.tag right) cc dd := by
  have eq := src.valid.agree src.shell left.property right.property ((src.simple left).ne ne)
    ⟨src.verts_mem _ _,src.verts_mem _ _⟩ ⟨one.symm ▸ src.verts_mem right cc,two.symm ▸ src.verts_mem right dd⟩
  change Glue.lookup _ (src.tag left) (src.num left _) (src.num left _) =
    Glue.lookup _ (src.tag right) (src.num right _) (src.num right _) at eq
  rw [src.num_verts,src.num_verts,one,two,src.num_verts,src.num_verts] at eq
  exact eq

theorem degree_at (cell : src.Cell) {left right : Fin 4}
    (hi : Ball.inner src.ball (src.verts cell left) (src.verts cell right)) :
    valence src.ball (src.verts cell left) (src.verts cell right) =
      target Q (Glue.lookup (edge (restricted Q)) (src.tag cell) left right) := by
  obtain ⟨axis,hv,he⟩ := src.valid _ _ hi
  have eq := he _ cell.property ⟨src.verts_mem _ _,src.verts_mem _ _⟩
  change Glue.lookup _ (src.tag cell) (src.num cell _) (src.num cell _) = axis at eq
  rw [src.num_verts,src.num_verts] at eq
  rwa [eq]

def seen : Set (Sheet Q) := Set.range src.tag

def Neighbors (cell other : src.Cell) (side : Fin 4) :=
  cell ≠ other ∧ ∀ idx, idx ≠ side → src.verts cell idx ∈ Set.range other.val

theorem sides (side : Fin 4) : ∃ left middle right : Fin 4,
    left ≠ middle ∧ left ≠ right ∧ middle ≠ right ∧
    ∀ idx, idx ≠ side ↔ idx = left ∨ idx = middle ∨ idx = right := (by decide :
  ∀ side : Fin 4, ∃ left middle right : Fin 4, left ≠ middle ∧ left ≠ right ∧ middle ≠ right ∧
    ∀ idx, idx ≠ side ↔ idx = left ∨ idx = middle ∨ idx = right) side

theorem across {cell other : src.Cell} {side : Fin 4} (hn : src.Neighbors cell other side) :
    ((restricted Q).mate (src.tag cell,side)).1 = src.tag other ∧
    ∀ idx, idx ≠ side → src.verts cell idx =
      src.verts other (Glue.transport (restricted Q) (src.tag cell,side) idx) := by
  obtain ⟨left,middle,right,lm,lr,mr,cover⟩ := sides side
  have triple : Triple cell.val (src.verts cell left) (src.verts cell middle) (src.verts cell right) :=
    ⟨⟨src.verts_mem _ _,src.verts_mem _ _⟩,src.verts_mem _ _⟩
  have hit := hn.2
  obtain ⟨miss,dst,hm,agree⟩ := src.paint.across _ cell.property _ other.property
    (fun he => hn.1 (Subtype.ext he)) _ _ _
    ⟨(src.simple cell).ne lm,(src.simple cell).ne lr,(src.simple cell).ne mr,_,cell.property,triple⟩
    triple ⟨⟨hit left ((cover _).mpr (by simp)),hit middle ((cover _).mpr (by simp))⟩,
      hit right ((cover _).mpr (by simp))⟩
  have all (idx : Fin 4) (ne : idx ≠ side) : idx ≠ miss ∧ src.num other (src.verts cell idx) =
      Glue.transport (restricted Q) (src.tag cell,miss) idx := by
    have found := agree (src.verts cell idx) (by rcases (cover _).mp ne with rfl|rfl|rfl <;> simp)
    change src.num cell (src.verts cell idx) ≠ miss ∧ src.num other (src.verts cell idx) =
      Glue.transport (restricted Q) (src.tag cell,miss) (src.num cell (src.verts cell idx)) at found
    rwa [src.num_verts] at found
  have eq : miss = side := by by_contra ne; exact (all miss ne).1 rfl
  subst miss
  refine ⟨congrArg Prod.fst hm,fun idx ne => ?_⟩
  rw [← (all idx ne).2,src.verts_num other (hit idx ne)]

structure Link (src dst : Stage Q) where
  inc : src.V ↪ dst.V
  code : ∀ point, dst.code (inc point) = src.code point
  sub : (enlarge inc src.ball).blocks ⊆ dst.ball.blocks
  same : (src.paint.enlarge inc).same dst.paint
  closed : ∀ left right, ¬rim dst.ball (inc left) (inc right)

theorem next (large : ∀ axis, 7 ≤ target Q axis) : ∃ dst, Nonempty (Link src dst) := by
  obtain ⟨dst,inc,code,sub,same,closed⟩ := src.advance large
  exact ⟨dst,⟨⟨inc,code,sub,same,closed⟩⟩⟩

namespace Link
variable {src dst : Stage Q} (step : Link src dst)

theorem mem {cell} (hc : cell ∈ src.ball.blocks) : step.inc ∘ cell ∈ dst.ball.blocks :=
  step.sub (in_enlarge _ hc)

theorem tag_eq {cell} (hc : cell ∈ src.ball.blocks) :
    (dst.paint.dye (step.inc ∘ cell)).tag = (src.paint.dye cell).tag := by
  rw [← step.same _ (in_enlarge _ hc),Paint.tag_enlarge]

theorem num_eq {cell} (hc : cell ∈ src.ball.blocks) (point : src.V) :
    (dst.paint.dye (step.inc ∘ cell)).num (step.inc point) = (src.paint.dye cell).num point := by
  rw [← step.same _ (in_enlarge _ hc),Paint.num_enlarge]

theorem inner {left right : src.V} (ne : left ≠ right) {cell} (hc : cell ∈ src.ball.blocks)
    (pair : contains cell left right) : Ball.inner dst.ball (step.inc left) (step.inc right) :=
  ⟨step.inc.injective.ne ne,⟨_,step.mem hc,(contains_embed _ _ _ _).mpr pair⟩,step.closed _ _⟩

def lift (cell : src.Cell) : dst.Cell := ⟨_,step.mem cell.property⟩

theorem lift_inj : Function.Injective step.lift := fun _ _ he =>
  Subtype.ext (funext fun idx => step.inc.injective (congrFun (congrArg Subtype.val he) idx))

theorem tag_lift (cell : src.Cell) : dst.tag (step.lift cell) = src.tag cell := step.tag_eq cell.property

theorem verts_lift (cell : src.Cell) (idx : Fin 4) :
    dst.verts (step.lift cell) idx = step.inc (src.verts cell idx) := by
  have hm : step.inc (src.verts cell idx) ∈ Set.range (step.lift cell).val :=
    (mem_range_embed step.inc).mpr (src.verts_mem _ _)
  have he : dst.num (step.lift cell) (step.inc (src.verts cell idx)) = idx :=
    (step.num_eq cell.property _).trans (src.num_verts _ _)
  exact (congrArg (dst.verts (step.lift cell)) he.symm).trans (dst.verts_num _ hm)

theorem adjacent (cell : src.Cell) (side : Fin 4) :
    ∃ other : dst.Cell, dst.Neighbors (step.lift cell) other side := by
  obtain ⟨left,middle,right,lm,lr,mr,cover⟩ := sides side
  let old := step.lift cell
  have hn : ¬rim dst.ball (dst.verts old left) (dst.verts old middle) := by
    rw [show old = step.lift cell from rfl,step.verts_lift,step.verts_lift]
    exact step.closed _ _
  have triple : Triple old.val (dst.verts old left) (dst.verts old middle) (dst.verts old right) :=
    ⟨⟨dst.verts_mem _ _,dst.verts_mem _ _⟩,dst.verts_mem _ _⟩
  by_contra none
  apply hn
  refine ⟨_,⟨(dst.simple old).ne lm,(dst.simple old).ne lr,(dst.simple old).ne mr,
    _,old.property,triple⟩,_,⟨old.property,triple⟩,?_⟩
  rintro other ⟨ho,⟨ha,hb⟩,hc⟩
  by_contra ne
  refine none ⟨⟨other,ho⟩,fun he => ne (congrArg Subtype.val he.symm),?_⟩
  intro idx hi
  rcases (cover idx).mp hi with rfl|rfl|rfl
  · exact ha
  · exact hb
  exact hc

theorem neighbor (cell : src.Cell) (side : Fin 4) : ∃ other : dst.Cell,
    step.lift cell ≠ other ∧ ((restricted Q).mate (src.tag cell,side)).1 = dst.tag other ∧
      ∀ idx, idx ≠ side → step.inc (src.verts cell idx) =
        dst.verts other (Glue.transport (restricted Q) (src.tag cell,side) idx) := by
  obtain ⟨other,hn⟩ := step.adjacent cell side
  have he := dst.across hn
  simp only [step.tag_lift,step.verts_lift] at he
  exact ⟨other,hn.1,he⟩

include step

theorem keep : src.seen ⊆ dst.seen := by
  rintro _ ⟨cell,rfl⟩
  exact ⟨_,step.tag_lift cell⟩

theorem add {sheet} (hs : sheet ∈ src.seen) (side : Fin 4) :
    ((restricted Q).mate (sheet,side)).1 ∈ dst.seen := by
  obtain ⟨cell,rfl⟩ := hs
  obtain ⟨other,_,he,_⟩ := step.neighbor cell side
  exact ⟨other,he.symm⟩

theorem across_of_injective (inj : Function.Injective dst.tag) {cell other : src.Cell}
    {side : Fin 4} (he : ((restricted Q).mate (src.tag cell,side)).1 = src.tag other)
    (idx : Fin 4) (ne : idx ≠ side) : src.verts cell idx =
      src.verts other (Glue.transport (restricted Q) (src.tag cell,side) idx) := by
  obtain ⟨actual,_,tagEq,points⟩ := step.neighbor cell side
  have eq : actual = step.lift other := inj (tagEq.symm.trans (he.trans (step.tag_lift other).symm))
  have h := points idx ne
  rw [eq,step.verts_lift] at h
  exact step.inc.injective h

end Link
end Stage

structure Chain (Q : Pairing T) (base : T) where
  stage : ℕ → Stage Q
  root : (stage 0).Cell
  seed : (Component.mark Q).label ((stage 0).tag root) = Gallery.anchor Q base
  step : ∀ index, Stage.Link (stage index) (stage (index+1))

theorem chain_single (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q)) (base : T) :
    ∃ seq : Chain Q base, (seq.stage 0).ball.blocks = {seq.root.val} := by
  obtain ⟨anchor,ha⟩ := Component.onto Q (Gallery.anchor Q base)
  obtain ⟨first,cell,hc,he,hb⟩ := Stage.start_single anchor
  let advance := fun src : Stage Q => (src.next (high seven rel)).choose
  let stage : ℕ → Stage Q := Nat.rec first (fun _ src => advance src)
  refine ⟨⟨stage,⟨cell,hc⟩,(congrArg (Component.mark Q).label he).trans ha,fun index => ?_⟩,hb⟩
  exact Classical.choice (((stage index).next (high seven rel)).choose_spec)

theorem chain (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q)) (base : T) :
    Nonempty (Chain Q base) := ⟨(chain_single seven rel base).choose⟩

namespace Chain
variable {base : T} (seq : Chain Q base)

theorem seed_seen : ∃ sheet ∈ (seq.stage 0).seen, (Component.mark Q).label sheet = Gallery.anchor Q base :=
  ⟨_,⟨seq.root,rfl⟩,seq.seed⟩

theorem keep (index : ℕ) : (seq.stage index).seen ⊆ (seq.stage (index+1)).seen :=
  (seq.step index).keep

theorem add (index : ℕ) (sheet) (hs : sheet ∈ (seq.stage index).seen) (side : Fin 4) :
    ((restricted Q).mate (sheet,side)).1 ∈ (seq.stage (index+1)).seen := (seq.step index).add hs side

end Chain

end CFMP7.Combinatorics.StepTower
