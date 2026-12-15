import Lean_Code.Proofs.Local.MetricBoundary
import Lean_Code.Proofs.Descent.ChamberTile

/-! Proposition prop:canonical with the intrinsic metric and lifted
covering conventions of §7. Both local isometry and identification of
the geometric boundary follow from radial distances. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Descent

theorem chamber_data {W : Type} {n : W → V4} {Y : Type} [ty : TopologicalSpace Y]
    {p : wallRegion n → Y} {B : Set Y}
    (d : MetricSpace Y) (ht : metricTopology d = ty) (dy : @Marking.Intrinsic Y d)
    (chart : letI := d; ∀ y, LocalChart B y)
    (hn : WallNormals n) (hp : IsCoveringMap p)
    (h : ∀ a, ∀ᶠ b in 𝓝 a, Real.cosh (@dist _ d.toDist (p a) (p b)) = -lorentz (vec a) (vec b)) :
    (∀ x, x.val ∈ frontier (wallRegion n) ↔ p x ∈ B) ∧
    ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      Real.cosh (@dist _ d.toDist (p y) (p z)) = -lorentz (vec y) (vec z) := by
  subst ty
  letI : MetricSpace Y := d
  exact ⟨projection_boundary hn hp dy h chart,projection_metric hp dy h⟩

variable {T W : Type} {P : Pairing T} {A : T → Realization.Gram}
    {c : Compatible P A} {d : MetricSpace (Glued c)}
    {n : W → V4} {p : wallRegion n → Glued c}

/-- The metric, lifts and boundary are all taken on one gluing. -/
theorem chamber_of_cover (ht : metricTopology d = (inferInstance : TopologicalSpace (Glued c)))
    (dy : @Marking.Intrinsic (Glued c) d)
    (chart : letI := d; ∀ y, LocalChart (boundary c) y)
    (pieces : LocalPieces c d) (ord : ∀ t, Ordinary (A t))
    (hn : WallNormals n) (hp : IsCoveringMap p) (onto : Function.Surjective p)
    (h : ∀ a, ∀ᶠ b in 𝓝 a, Real.cosh (@dist _ d.toDist (p a) (p b)) = -lorentz (vec a) (vec b)) :
    Chamber c d n p := by
  obtain ⟨hb,hm⟩ := chamber_data d ht dy chart hn hp h
  exact ⟨hn,hp,onto,hb,hm,pieces,ord⟩


theorem all_valences [Finite T] [Nonempty T] {L : Edge P → ℝ} (hl : ∀ e, 1 < Real.cosh (L e))
    (hc : ∀ (t : T) (j k : Fin 6), 2 * Real.cosh (L (read P (t,j))) <
      1 + 3 * Real.cosh (L (read P (t,k))))
    (ord : ∀ t, Ordinary (gramOf (edgeMap P) _ hl t)) :
    let c := gramOf_compatible (edgeMap P) _ hl
    ∀ (d : MetricSpace (Glued c)), metricTopology d = (inferInstance : TopologicalSpace (Glued c)) →
      @Marking.Intrinsic (Glued c) d → (letI := d; ∀ y, LocalChart (boundary c) y) →
      LocalPieces c d → ∀ (p : wallRegion n → Glued c), WallNormals n → IsCoveringMap p →
      Function.Surjective p →
      (∀ a, ∀ᶠ b in 𝓝 a, Real.cosh (@dist _ d.toDist (p a) (p b)) = -lorentz (vec a) (vec b)) →
      ∃ g : Chamber c d n p, Decomposes n g.hn g.tile := by
  intro c d ht dy chart pieces p hn hp onto h
  let g := chamber_of_cover ht dy chart pieces ord hn hp onto h
  exact ⟨g,geometric hl hc g⟩

/-- Nonvacuity on the actual developments constructed in §7. -/
theorem chamber_of_model
    (ht : metricTopology d = (inferInstance : TopologicalSpace (Glued c)))
    (dy : @Marking.Intrinsic (Glued c) d)
    (chart : letI := d; ∀ y, LocalChart (boundary c) y)
    (pieces : LocalPieces c d) (ord : ∀ t, Ordinary (A t))
    (S : Family.Weak.Model c d) : Chamber c d S.n S.π :=
  chamber_of_cover ht dy chart pieces ord S.hn S.proj.cover S.proj.onto S.proj.radial

end CFMPA.Kojima
