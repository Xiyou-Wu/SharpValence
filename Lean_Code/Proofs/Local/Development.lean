import Lean_Code.Proofs.Local.Gallery
import Lean_Code.Proofs.Hessian.Frame
import Lean_Code.Proofs.Global.FrameCol

/-! R2 §12. Develop every lift without any valence hypothesis. -/
noncomputable section
namespace CFMPA.Kojima.Chamber
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology
open CFMPA.Descent
variable {T I : Type} {P : Pairing T} {A : T → Realization.Gram} {n : I → V4}
  {c : Compatible P A} {d : MetricSpace (Glued c)} {p : wallRegion n → Glued c}
  (h : Chamber c d n p)

def tile (a : BlockLift c p) : Tile n :=
  let q := frame_lift (h.ordinary a.base) a.f (h.metric_lift a)
  let r := frame_col h.hn (h.ordinary a.base) a.f (h.boundary_lift a) q.choose
    q.choose_spec.1 q.choose_spec.2
  ⟨A a.base, q.choose,fun i => (r i).choose,fun i => (r i).choose_spec,q.choose_spec.1⟩

theorem point_eq (a : BlockLift c p) (x : Piece (A a.base)) :
    (h.tile a).point h.hn x = (a.f x).val :=
  Subtype.ext ((frame_lift (h.ordinary a.base) a.f (h.metric_lift a)).choose_spec.2 x)

theorem shares : Development.Shares h.lifted h.tile := by
  intro a i
  apply shared_label h.hn (h.tile a) (h.tile (h.next a i)) i (P.label a.base i) (c a.base i)
  intro x
  exact (h.point_eq a _).trans ((congrArg Subtype.val (h.glue a i x)).trans
    (h.point_eq (h.next a i) _).symm)

theorem projection : Projection c d h.hn h.tile BlockLift.base p := by
  refine ⟨h.cover,h.onto,?_,?_⟩
  · intro x
    obtain ⟨U,hu,um⟩ := h.metric x
    filter_upwards [hu] with y hy
    exact um x (mem_of_mem_nhds hu) y hy
  intro a u v eq
  have he : u = v := Subtype.ext eq
  subst v
  exact (congrArg p (show (⟨_,(h.tile a).mem h.hn u⟩ : wallRegion n) =
    a.f u from Subtype.ext (h.point_eq a u))).trans (a.proj u)

include h in
theorem distinct (a b : BlockLift c p)
    (x : Piece (A a.base)) (y : Piece (A b.base)) (hx : ∀ i, 0 < x.val i)
    (he : a.f x = b.f y) : a = b := by
  apply h.equal a b x y _ he
  apply interior_unique c hx
  exact (a.proj _).symm.trans ((congrArg p he).trans (b.proj _))

end CFMPA.Kojima.Chamber
