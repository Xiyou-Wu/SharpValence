import Lean_Code.Foundations.Shared.Spec
import Lean_Code.Foundations.Descent.Deck
import Lean_Code.Foundations.Descent.Chart
import Lean_Code.Foundations.Descent.Volume
import Lean_Code.Foundations.Geometry.Metric

noncomputable section
namespace CFMP7.Assembly
open Realization Spec Descent
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}
variable {c : Compatible P G} {Z : Type} [MetricSpace Z]

/-- Every marked block has a continuous, locally isometric lift. The
lifting space need not have the same topology as the marked quotient. -/
def LiftPieces (c : Compatible P G) (q : Z → Glued c) : Prop :=
  ∀ t, ∃ f : Piece (G t) → Z, Continuous f ∧ (∀ x, q (f x) = point c t x) ∧
    ∀ x, ∃ U : Set (Piece (G t)), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, Real.cosh (dist (f y) (f z)) = distCosh (G t) y.val z.val

theorem pieces_down {q : Z → Glued c} (h : IsometricProjection q) (hl : LiftPieces c q) :
    LocalPieces c h.metric := by
  letI := h.metric
  intro t x
  obtain ⟨f,hf,he,hu⟩ := hl t
  obtain ⟨U,ho,hx,hd⟩ := hu x
  obtain ⟨r,hr,hi⟩ := h.local_isometry (f x)
  refine ⟨U ∩ (f ⁻¹' Metric.ball (f x) r), ho.inter (Metric.isOpen_ball.preimage hf),
    ⟨hx, Metric.mem_ball_self hr⟩, fun y hy z hz => ?_⟩
  rw [← he, ← he, (hi r le_rfl).2 _ hy.2 _ hz.2]
  exact hd y hy.1 z hz.1

variable [Fintype T]

theorem atlas_of_projection {q : Z → Glued c}
    (h : IsometricProjection q) (hl : LiftPieces c q)
    (hc : ∀ z, LocalChart (q ⁻¹' boundary c) z) : Atlas c := by
  refine ⟨h.metric, rfl, pieces_down h hl, ?_⟩
  letI := h.metric
  letI : CompactSpace (Glued c) := glued_compact c
  have ha := h.charts hc
  exact ⟨inferInstance, finite_volume ha, ha⟩

theorem atlas_of_cover [SimplyConnectedSpace Z] [LocPathConnectedSpace Z]
    {q : Z → Glued c} (cov : IsCoveringMap q) (surj : Function.Surjective q)
    (iso : ∀ g : Z ≃ₜ Z, q ∘ g = q → Isometry g) (hl : LiftPieces c q)
    (hc : ∀ z, LocalChart (q ⁻¹' boundary c) z) : Atlas c :=
  atlas_of_projection (projection_of_cover cov surj iso) hl hc

/-- Component-independent variant. Transitivity is only within each fibre. -/
def Develops (c : Compatible P G) : Prop :=
  ∃ (Z : Type) (_m : MetricSpace Z) (q : Z → Glued c),
    IsometricProjection q ∧ LiftPieces c q ∧ ∀ z, LocalChart (q ⁻¹' boundary c) z

theorem realized_of_development {X : Spec.Edge P → ℝ} (s : Closed P X)
    (h : Develops (gramOf_compatible (Spec.edgeMap P) X s.pos)) : Realized P := by
  obtain ⟨Z,m,q,hq,hl,hc⟩ := h
  exact ⟨X,s,marked_pieces _,atlas_of_projection hq hl hc⟩

end CFMP7.Assembly
