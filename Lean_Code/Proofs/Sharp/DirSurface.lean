import Lean_Code.Proofs.Sharp.Source
import Lean_Code.Proofs.Sharp.DirArea
import Lean_Code.Proofs.Hessian.DirAtlas
import Lean_Code.Proofs.Descent.DirEuler

/-! R2 Lemma 7.2. The target need not be supplied with a triangulation.
The source vertices are cycles of the corner permutation, the edges are
pairs of darts. Euler characteristic on the target is computed by the
actual Dirichlet star. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane CFMPA.Dir Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X Y F : Type} [Fintype F] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]

def vertexRel (next : Equiv.Perm (Dart F)) :=
  Relation.EqvGen.setoid (fun i j => next i = j)

abbrev SurfaceVertices (next : Equiv.Perm (Dart F)) := Quotient (vertexRel next)

def sourceVertex (next : Equiv.Perm (Dart F)) (j : Dart F) : SurfaceVertices next :=
  Quotient.mk _ j

omit [Fintype F] in
theorem vertex_step (next : Equiv.Perm (Dart F)) (j : Dart F) :
    sourceVertex next (next j) = sourceVertex next j :=
  (Quotient.sound (show (vertexRel next).r j (next j) from .rel _ _ rfl)).symm

def surfaceEuler (p : Plane → Y) (o : H) : ℤ := euler (Deck p) o p

def SectorConclusion (t : F → Triangle) (η : F → ℤ)
    (next : Equiv.Perm (Dart F)) {β : F → Plane → X} (a : SideAtlas t β)
    (p : Plane → Y) (o : H) (f : X → Y) (label : X → F) : Prop :=
  (∃ x, RegularValue p t x) ∧
  ∃ (d : ℤ) (k : SurfaceVertices next → ℤ),
    (∀ y, RegularValue p t y → localDegrees f label η y = d) ∧
    (∀ a, atVertex (sourceVertex next) (fun j => (η j.1 : ℝ) * (t j.1).angle j.2) a =
        2*π*k a) ∧
    (reversals (fun i => (η i : ℝ)) : ℤ) +
      (∑ᶠ u, (k u - 1)) = d*surfaceEuler p o - sourceEuler a (sourceVertex next) ∧
    (d = 1 → sourceEuler a (sourceVertex next) = surfaceEuler p o → (∀ v, 0 < k v) →
      (∀ g, η g = 1) ∧ (∀ v, k v = 1) ∧ ∃ e : X ≃ₜ Y, ⇑e = f)

theorem dir_surface [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (p : Plane → Y)
    (hp : IsCoveringMap (fun x : H => p x.val))
    (hmetric : IsometricProjection μ p {z | 0 < z.2})
    (D' : Y → Y → ℝ)
    (hd : ∀ z : H, ∀ᶠ w : H in 𝓝 z, D' (p z.val) (p w.val) = D z w)
    (o : H) (hX : SurfaceAtlas X) (f : X → Y) (hf : Continuous f)
    (t : F → Triangle) (next : Equiv.Perm (Dart F))
    (η : F → ℤ) (hs : ∀ g, η g = 1 ∨ η g = -1)
    (ha : TangentAtlas t next (fun g => (η g : ℝ)))
    (label : X → F) (β : F → Plane → X) (h : FaceCharts p t f label β)
    (hb : ∀ i, ContinuousOn (β i) (t i).points) (a : SideAtlas t β)
    (ho : Sided p a (fun g => (η g : ℝ))) :
    SectorConclusion t η next a p o f label := by
  let act := deck_action p hp D' hd
  letI : Finite (Edge (Deck p) o) := finite_edges act o
  letI := Fintype.ofFinite (Edge (Deck p) o)
  letI := act.quot_finite o p
  letI := Fintype.ofFinite (QuotVertex (Deck p) o p)
  letI := Fintype.ofFinite (SurfaceVertices next)
  obtain ⟨u,w,l,hχ,ht,hc⟩ :=
    dirichlet_target act o p hp (cover_surjective p hp) (deck_group p hp)
  unfold SectorConclusion
  simp only [finsum_eq_sum_of_fintype]
  exact turn_surface μ p hp hmetric hX (cover_atlas p hp) f hf t (sourceVertex next)
    next (vertex_step next) η hs ha u w _ _ (source_twice a (sourceVertex next)) hχ ht
    label β h hb a ho l _ hc

end CFMPA.Sharp
