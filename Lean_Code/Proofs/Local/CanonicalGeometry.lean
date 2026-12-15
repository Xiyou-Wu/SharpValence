import Lean_Code.Proofs.Sharp.Developed
import Lean_Code.Proofs.Local.TiltCriterion

/-! R2 Proposition prop:canonical with its original geometric assumptions.
Local charts in the glued manifold are sufficient. No covering, developing
map, wall system, or minimum valence is assumed. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel CFMP7.Descent.Rigidity

theorem develops_atlas : DevelopsAtlas := by
  intro Y _ _ _ bd hb h
  exact CFMPA.Development.developed hb h

variable {T U : Type} [Fintype T] [Nonempty T] [Fintype U] [Nonempty U]
  {P : Pairing T} {Q : Pairing U} {L : Edge P → ℝ} {M : Edge Q → ℝ}

theorem geometric_metric (conn : PreconnectedSpace (FixedCore P))
    (h : Geometry P L) (hc : TiltCriterion P L) :
    let c := gramOf_compatible (edgeMap P) (Real.cosh ∘ L) (fun e => Local.cosh_gt (h.1 e))
    ∀ d : MetricSpace (Glued c), metricTopology d = (inferInstance : TopologicalSpace (Glued c)) →
      LocalPieces c d → (letI := d; ∀ y, LocalChart (boundary c) y) →
      ∃ (W : Type) (n : W → V4) (p : wallRegion n → Glued c)
        (g : Chamber c d n p), Decomposes n g.hn g.tile := by
  intro c d ht blocks chart
  obtain ⟨cl,_⟩ := h.2
  obtain ⟨W,n,p,g⟩ := chamber_from_atlas develops_atlas conn c cl.ordinary d ht blocks chart
  exact ⟨W,n,p,g,geometric cl.pos hc.pairs g⟩

theorem prop_canonical (conn : PreconnectedSpace (FixedCore P))
    (h : Geometry P L) (hc : TiltCriterion P L) :
    ActualCanonical (gramOf_compatible (edgeMap P) (Real.cosh ∘ L)
      (fun e => Local.cosh_gt (h.1 e))) :=
  tilt_atlas develops_atlas conn h hc

theorem geometric_iff (conn : PreconnectedSpace (FixedCore P))
    (conn' : PreconnectedSpace (FixedCore Q)) (h : Geometry P L) (k : Geometry Q M)
    (hc : TiltCriterion P L) (hc' : TiltCriterion Q M) :
    Nonempty (FixedCore P ≃ₜ FixedCore Q) ↔ Nonempty (PairingIso P Q) :=
  extremal_models_iff (prop_canonical conn h hc) (prop_canonical conn' k hc')

end CFMPA.Kojima
