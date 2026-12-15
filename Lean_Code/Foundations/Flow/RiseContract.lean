import Lean_Code.Foundations.Flow.RiseDisplay
import Lean_Code.Foundations.Flow.SingleNextTicket
import Lean_Code.Foundations.Combinatorics.PortBoundaryTips

noncomputable section
namespace CFMP7.Flow.ShellRoute
open Ball Combinatorics Combinatorics.StepTower Combinatorics.Expansion DoubleStep
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux src later : Stage Q}
  {step : Stage.Rise prev aux} {batch : Batch src.V} {plan : Schedule batch} {pins : Pins plan}

def kind : Row → Side
  | .merge => .M
  | .single => .S
  | _ => .N

def accepts (row : Row) (flip : Bool) (other : Row) : Prop :=
  match row with
  | .two first second => (if flip then second else first) = kind other
  | .merge => kind other = .N
  | .single => flip = true ∧ kind other = .N
  | _ => False

theorem accepts.bid_pair {first second : Row} {left right : Bool}
    (one : accepts first left second) (two : accepts second right first) :
    bid first second left right ∨ bid second first right left := by
  have charge {aa bb : Side} {pos : Bool} {row : Row} (good : accepts (.two aa bb) pos row) :
      cost (.two aa bb) (highSlot pos) = Flow.D (ratio (kind row)) := by
    change (if pos then bb else aa) = kind row at good
    rw [← good]
    cases pos <;> rfl
  have regular {row : Row} {flag : Bool} {other : Row} (ok : accepts row flag other) :
      Wave.regular row := by cases row <;> simp_all only [Wave.regular,accepts]
  have ha := regular one
  have hb := regular two
  cases first <;> cases second <;> try contradiction
  · exact .inl ⟨.N,(charge one).ge,by rw [charge two]; simp [kind,ratio]⟩
  · exact .inl ⟨.M,(charge one).ge,by cases right <;> exact le_rfl⟩
  · exact .inl ⟨.S,(charge one).ge,by rw [two.1]; exact le_rfl⟩
  · exact .inr ⟨.M,(charge two).ge,by cases left <;> exact le_rfl⟩
  · exact .inr ⟨.S,(charge two).ge,by rw [one.1]; exact le_rfl⟩
  · simp [accepts,kind] at one

namespace Display
variable (view : Display src step pins) (large : ∀ axis, 7 ≤ target Q axis) (next : Stage.Rise aux later)
  (key : Key src pins)

def Allows (flip : Bool) (point : aux.V) :=
  ∀ other, view.base other = view.base key → view.tip other = point →
    accepts (pins.tariff src.ball key) flip (pins.tariff src.ball other)

def Sorted : Prop := ∃ neighbor : Bool → aux.V, Function.Injective neighbor ∧
  (∀ flip, outer aux.ball (view.base key) (view.tip key) (neighbor flip)) ∧
  ∀ flip, view.Allows key flip (neighbor flip)

theorem corner_at {point : aux.V} (face : outer aux.ball (view.base key) (view.tip key) point) :
    ∃ flip, next.layer.r.base (next.side (view.axis key) flip) =
      {next.inc (view.base key), next.inc (view.tip key), next.inc point} := by
  have tri := outer_embed next.inc face
  have aligned : outer (enlarge next.inc aux.ball) (next.layer.a (view.axis key))
      (next.layer.b (view.axis key)) (next.inc point) ∧
      ({next.layer.a (view.axis key),next.layer.b (view.axis key),next.inc point} : Set later.V) =
        {next.inc (view.base key),next.inc (view.tip key),next.inc point} := by
    rw [next.left,next.right]
    rcases view.order key with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [← ha,← hb]; exact ⟨tri,rfl⟩
    rw [← ha,← hb]
    exact ⟨Roof.outer_reorder tri (Set.insert_comm ..) tri.1.1.symm tri.1.2.2.1 tri.1.2.1,Set.insert_comm ..⟩
  rw [← aligned.2]
  rcases (next.layer.p (view.axis key)).ends aligned.1 with eq|eq
  · exact ⟨true,by rw [eq]; exact next.layer.left _⟩
  exact ⟨false,by rw [eq]; exact next.layer.right _⟩

theorem Sorted.turn {view : Display src step pins} {key : Key src pins} (sorted : view.Sorted key)
    (next : Stage.Rise aux later) :
    ∃ twist, ∀ flip, ∃ point, next.layer.r.base (next.side (view.axis key) (flip ^^ twist)) =
      {next.inc (view.base key), next.inc (view.tip key), next.inc point} ∧
      outer aux.ball (view.base key) (view.tip key) point ∧ view.Allows key flip point := by
  obtain ⟨neighbor,inj,tri,ok⟩ := sorted
  choose pick atWall using fun flip => view.corner_at next key (tri flip)
  have ne : pick false ≠ pick true := by
    intro same
    have eq := atWall false
    rw [same,atWall true] at eq
    have mem : next.inc (neighbor false) ∈ ({next.inc (view.base key), next.inc (view.tip key),
        next.inc (neighbor true)} : Set later.V) := by rw [eq]; simp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,EmbeddingLike.apply_eq_iff_eq] at mem
    exact inj.ne (by decide : false ≠ true)
      ((mem.resolve_left (tri false).1.2.1.symm).resolve_left (tri false).1.2.2.1.symm)
  refine ⟨pick false,fun flip => ⟨neighbor flip,?_,tri flip,ok flip⟩⟩
  have align : (flip ^^ pick false) = pick flip := by
    cases flip
    · simp
    cases ha : pick false <;> cases hb : pick true <;> first | rfl | exact (ne (ha.trans hb.symm)).elim
  rw [align,atWall]

end Display
end CFMP7.Flow.ShellRoute
