import Lean_Code.Proofs.Sharp.Opening
import Lean_Code.Proofs.Hessian.Surface

/-! R2 Lemma 7.2. The hypotheses here use regular fibers of the actual
continuous map, arbitrary geodesic edge identifications and a projection
which in locally isometric coordinates preserves the metric tensor.
No global open-map or fiber-integral hypothesis occurs. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X Y F : Type} [Fintype F] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {p : Plane → Y} {t : F → Triangle}
    {f : X → Y} {label : X → F} {β : F → Plane → X}

omit [TopologicalSpace Y] [T2Space X] [T2Space Y] in
theorem compact_of_faces (h : FaceCharts p t f label β)
    (hb : ∀ i, ContinuousOn (β i) (t i).points) : CompactSpace X := by
  have H : (univ : Set X) = ⋃ i, (β i) '' (t i).points := by
    refine eq_univ_of_forall (fun x => ?_) |>.symm
    obtain ⟨i,z,hz,rfl⟩ := h.cover x
    exact mem_iUnion.mpr ⟨i,z,hz,rfl⟩
  exact ⟨H.symm ▸ isCompact_iUnion (fun i => (t i).compact.image_of_continuousOn (hb i))⟩

variable [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [TopologicalSpace X] [T2Space X] [T2Space Y] in
theorem single_dense (h : FaceCharts p t f label β)
    (hp : ∀ g, LocalProjection μ p (t g).points)
    (hd : ∀ y, RegularValue p t y → ∑ g, ((faceFiber f label g y).ncard : ℝ) = 1) :
    Dense {y | ∃! x, f x = y} := by
  apply Measure.dense_of_ae (μ := μ)
  filter_upwards [regular_ae μ p t hp] with y hy
  have hcard : (f ⁻¹' {y}).ncard = 1 := by
    rw [← face_card f label y (finite_preimages μ p h hp y)]
    exact_mod_cast hd y hy
  obtain ⟨x,he⟩ := ncard_eq_one.mp hcard
  exact ⟨x,show x ∈ f ⁻¹' {y} from he.symm ▸ mem_singleton x,
    fun z hz => show z ∈ ({x} : Set X) from he ▸ (show z ∈ f ⁻¹' {y} from hz)⟩

theorem single_sheet_homeo (h : FaceCharts p t f label β)
    (hp : ∀ g, LocalProjection μ p (t g).points)
    (hd : ∀ y, RegularValue p t y → ∑ g, ((faceFiber f label g y).ncard : ℝ) = 1)
    (hX : SurfaceAtlas X) (hY : SurfaceAtlas Y)
    (hf : Continuous f) (hb : ∀ i, ContinuousOn (β i) (t i).points)
    (hcover : IsCoveringMap (fun x : {x : Plane // 0 < x.2} => p x.val))
    (hm : PairedArcs t β)
    (hr : ∀ i, ∃ K : Set Plane, K.Finite ∧ ∀ z ∈ frontier (t i).points, z ∉ K →
      z ∈ closure (interior (t i).points) ∧ ExteriorConnected (t i).points z) :
    ∃ e : X ≃ₜ Y, ⇑e = f := by
  letI := compact_of_faces h hb
  obtain ⟨B,hB,hopen⟩ := open_on_edges (projection_local hcover) h hb hm hr
  have hs := single_dense μ h hp hd
  have ho := open_remove_vertices f hf hX.no_isolated hY.punctured
    (finite_preimages μ p h hp) hB (hopen hs)
  exact homeo_of_dense_sheet f hf ho hs

end CFMPA.Sharp
