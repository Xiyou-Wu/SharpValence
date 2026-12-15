import Lean_Code.Foundations.Combinatorics.StepOrder

noncomputable section
namespace CFMP7.Combinatorics.StepTower
open Ball Flags Component Assembly Finset
open scoped Classical
variable {T : Type} [Fintype T] {Q : Pairing T} {P : Realization.Pairing T}
  (rel : Relabel P (Glue.pairing Q))
attribute [local instance] Stage.finite Stage.live

namespace Stage
variable (src : Stage Q) {dst : Stage Q}

theorem occupied : Nonempty src.Cell := by
  obtain ⟨cell,hc,_⟩ := src.used (Classical.arbitrary src.V)
  exact ⟨⟨cell,hc⟩⟩

def select : Sheet Q → src.Cell :=
  letI := src.occupied
  Function.invFun src.tag

theorem select_tag (inj : Function.Injective src.tag) (cell : src.Cell) :
    src.select (src.tag cell) = cell := by
  letI := src.occupied
  exact Function.leftInverse_invFun inj cell

theorem tag_select {sheet} (hs : sheet ∈ src.seen) : src.tag (src.select sheet) = sheet := by
  letI := src.occupied
  exact Function.invFun_eq hs

def window (link : Link src dst) (inj : Function.Injective dst.tag) :
    Window (Component.mark Q) rel where
  l := src.level rel
  seen := src.seen
  v sheet := src.verts (src.select sheet)
  block sheet := (src.layout rel).block (src.select sheet).val
  order sheet hs := by
    have he := (src.ordered rel).property (src.select sheet)
    rw [src.tag_select hs] at he
    exact he
  mem sheet _ := (src.layout rel).mem (src.select sheet).property
  allBlocks := by
    intro block hb
    obtain ⟨cell,hc,rfl⟩ := mem_image.mp hb
    let old : src.Cell := ⟨cell,hc⟩
    have unique : Function.Injective src.tag := by
      intro left right he
      exact link.lift_inj (inj (by rw [link.tag_lift,link.tag_lift,he]))
    refine ⟨src.tag old,⟨old,rfl⟩,?_⟩
    rw [src.select_tag unique]
  unique := by
    intro left hl right hr he
    have eq : src.select left = src.select right := Subtype.ext ((src.layout rel).inj src.ball
      (src.select left).property (src.select right).property he)
    exact (src.tag_select hl).symm.trans ((congrArg src.tag eq).trans (src.tag_select hr))
  across := by
    rintro ⟨sheet,side⟩ hs ho idx ne
    have he : ((restricted Q).mate (src.tag (src.select sheet),side)).1 =
        src.tag (src.select ((restricted Q).mate (sheet,side)).1) := by
      rw [src.tag_select hs,src.tag_select ho]
    have hv := link.across_of_injective inj he idx ne
    rw [src.tag_select hs] at hv
    exact hv
  sameEdge := by
    intro left hl right hr aa bb cc dd ne one two
    have he := src.sameEdge (src.select left) (src.select right) aa bb cc dd ne one two
    rw [src.tag_select hl,src.tag_select hr] at he
    exact he

end Stage

namespace Chain
variable {base : T} (seq : Chain Q base)

def Injective := ∀ index, Function.Injective (seq.stage index).tag

def window (inj : seq.Injective) (index : ℕ) : Window (Component.mark Q) rel :=
  (seq.stage index).window rel (seq.step index) (inj (index+1))

theorem window_verts (inj : seq.Injective) (index : ℕ) (cell : (seq.stage index).Cell) :
    (seq.window rel inj index).v ((seq.stage index).tag cell) = (seq.stage index).verts cell :=
  congrArg (seq.stage index).verts ((seq.stage index).select_tag (inj index) cell)

theorem window_block (inj : seq.Injective) (index : ℕ) (cell : (seq.stage index).Cell) :
    (seq.window rel inj index).block ((seq.stage index).tag cell) =
      ((seq.stage index).layout rel).block cell.val :=
  congrArg (fun other : (seq.stage index).Cell => ((seq.stage index).layout rel).block other.val)
    ((seq.stage index).select_tag (inj index) cell)

theorem window_keep (inj : seq.Injective) (index : ℕ) {sheet}
    (hs : sheet ∈ (seq.window rel inj index).seen) :
    (seq.window rel inj (index+1)).v sheet = (seq.step index).inc ∘ (seq.window rel inj index).v sheet ∧
    (seq.window rel inj (index+1)).block sheet =
      (seq.step index).inc ∘ (seq.window rel inj index).block sheet := by
  obtain ⟨cell,rfl⟩ := hs
  have tagEq := (seq.step index).tag_lift cell
  rw [seq.window_verts,seq.window_block,← tagEq,seq.window_verts,seq.window_block]
  exact ⟨funext ((seq.step index).verts_lift cell),(seq.step index).block_lift rel cell⟩

end Chain

variable (seq : ∀ base, Chain Q base) (inj : ∀ base, (seq base).Injective)

def growing : Growing rel where
  w index base := (seq base).window rel (inj base) index
  seed base := (seq base).seed_seen
  keep index base := (seq base).keep index
  add index base := (seq base).add index

theorem growing_shell (index : ℕ) (base : T) :
    Shellable ((growing rel seq inj).w index base).l.ball :=
  ((seq base).stage index).level_shell rel

theorem growing_long (index : ℕ) (base : T) :
    let level := ((growing rel seq inj).w index base).l
    ∃ raw : Ball.Complex level.V, LongConstruction raw ∧ @Qualified level.V level.finite raw ∧
      ∃ ord : EvenOrder level.V, level.ball = ord.copy raw := by
  let src := (seq base).stage index
  exact ⟨src.ball,src.long,src.ok,src.layout rel,rfl⟩

theorem of_injective (seven : Spec.Seven P)
    (injective : ∀ base, ∀ stages : Chain Q base, stages.Injective) :
    ∃ tower : Growing rel, ∀ index base, Shellable (tower.w index base).l.ball := by
  let stages := fun base => Classical.choice (chain seven rel base)
  let faithful := fun base => injective base (stages base)
  exact ⟨growing rel stages faithful,growing_shell rel stages faithful⟩

theorem windows (injective : ∀ (T : Type) [Fintype T] [Nonempty T] (P : Realization.Pairing T),
    Spec.Seven P → ∀ (Q : Pairing T), Relabel P (Glue.pairing Q) →
    ∀ base, ∀ stages : Chain Q base, stages.Injective) : WindowsExist := by
  intro T _ _ P seven Q rel
  exact ⟨(of_injective rel seven (injective T P seven Q rel)).choose⟩

end CFMP7.Combinatorics.StepTower
