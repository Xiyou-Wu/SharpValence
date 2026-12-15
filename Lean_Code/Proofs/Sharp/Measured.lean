import Lean_Code.Proofs.Sharp.Geodesic
import Lean_Code.Proofs.Sharp.Sides
import Lean_Code.Proofs.Hessian.EdgeRegular
import Lean_Code.Proofs.Local.OpenMeasure
import Lean_Code.Proofs.Volume.AreaMetric

/-! R2 Lemma 7.2. The analytic surface formula and the degree-one
conclusion. Triangulated surfaces are described by their charts. Degree
is specified by the signed count of points of the actual regular fibers. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X Y F G V U : Type} [Fintype F] [Fintype G] [Fintype V] [Fintype U]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]

theorem surface_formula (μ : Measure Y) [IsFiniteMeasure μ] (p : Plane → Y)
    (hcover : IsCoveringMap (fun x : {x : Plane // 0 < x.2} => p x.val))
    (hmetric : IsometricProjection μ p {z | 0 < z.2})
    (hX : SurfaceAtlas X) (hY : SurfaceAtlas Y)
    (f : X → Y) (hf : Continuous f)
    (t : F → Triangle) (v : Dart F → V)
    (next : Equiv.Perm (Dart F)) (hv : ∀ j, v (next j) = v j)
    (η : F → ℝ) (hs : ∀ g, η g = 1 ∨ η g = -1)
    (r : Dart F → Angle)
    (hr : ∀ j, ((η j.1 * (t j.1).angle j.2 : ℝ) : Angle) = r (next j) - r j)
    (u : G → Triangle) (w : Dart G → U)
    (d χX χY : ℤ)
    (hx : 2*χX = 2*(Fintype.card V : ℤ) - Fintype.card F)
    (hy : 2*χY = 2*(Fintype.card U : ℤ) - Fintype.card G)
    (ht : ∀ y, atVertex w (fun j => (u j.1).angle j.2) y = 2*π)
    (label : X → F) (β : F → Plane → X) (h : FaceCharts p t f label β)
    (hb : ∀ i, ContinuousOn (β i) (t i).points) (a : SideAtlas t β)
    (l : Y → G) (γ : G → Plane → Y) (hc : FaceCharts p u id l γ)
    (hdeg : ∀ y, RegularValue p t y →
      ∑ g, η g * ((faceFiber f label g y).ncard : ℝ) = d) :
    ∃ k : V → ℤ, (∀ a, atVertex v (fun j => η j.1 * (t j.1).angle j.2) a = 2*π*k a) ∧
      (reversals η : ℤ) + ∑ a, (k a - 1) = d*χY - χX ∧
      (d = 1 → χX = χY → (∀ a, 0 < k a) →
        (∀ g, η g = 1) ∧ (∀ a, k a = 1) ∧ ∃ e : X ≃ₜ Y, ⇑e = f) := by
  have H := hmetric.local_area
  have hp (g) : LocalProjection μ p (t g).points := fun z hz => H _ ((t g).positive hz)
  have hq (g) : LocalProjection μ p (u g).points := fun z hz => H _ ((u g).positive hz)
  haveI := projection_positive (projection_local hcover) hc H
  obtain ⟨k,hk,hk'⟩ := hyperbolic_surface μ p t v next hv η hs r hr u w d χX χY hx hy ht hp hq
    h hc hdeg
  refine ⟨k,hk,hk',?_⟩
  rintro rfl rfl hpos
  obtain ⟨hη,h1⟩ := no_reversals η hs k hpos (by simpa using hk')
  have hd (y) (hy : RegularValue p t y) : ∑ g, ((faceFiber f label g y).ncard : ℝ) = 1 := by
    simpa [hη] using hdeg y hy
  exact ⟨hη,h1,single_sheet_homeo μ h hp hd hX hY hf hb hcover (paired_of_sides a)
    (fun i => (t i).edge_regular)⟩

end CFMPA.Sharp
