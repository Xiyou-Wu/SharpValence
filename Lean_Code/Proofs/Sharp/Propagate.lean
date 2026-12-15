import Lean_Code.Proofs.Sharp.Index
import Lean_Code.Proofs.Hessian.RemovePoints

/-! Regular-value degree of a geodesic surface map from a single
reference point, by constancy of the signed count. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped unitInterval Classical
variable {X Y F : Type} [TopologicalSpace Y]

theorem constant_at_regular {R : Y → Prop} {S : Set Y}
    (hd : Dense {y | R y}) (hs : IsPreconnected S)
    (u : Y → ℝ) (hl : ∀ y ∈ S, ∃ c, ∀ᶠ z in 𝓝 y, R z → u z = c)
    {x : Y} (hx : x ∈ S) (hr : R x) (y : Y) (hy : y ∈ S) (hry : R y) :
    u y = u x := by
  let A := interior {z | R z → u z = u x}
  let B := interior {z | R z → u z ≠ u x}
  have hw : Disjoint A B := by
    refine disjoint_left.mpr fun z ha hb => ?_
    obtain ⟨w,hr,hA,hB⟩ := hd.exists_mem_open (isOpen_interior.inter isOpen_interior)
      (show (A ∩ B).Nonempty from ⟨z,ha,hb⟩)
    exact interior_subset hB hr (interior_subset hA hr)
  have hc : S ⊆ A ∪ B := by
    intro w h
    obtain ⟨c,hc⟩ := hl w h
    by_cases he : c = u x
    · exact .inl (mem_interior_iff_mem_nhds.mpr (he ▸ hc))
    exact .inr (mem_interior_iff_mem_nhds.mpr
      (hc.mono fun z hz hr h => he ((hz hr).symm.trans h)))
  have ha : x ∈ A := (hc hx).resolve_right (fun hb => interior_subset hb hr rfl)
  have hh := hs.subset_left_of_subset_union isOpen_interior isOpen_interior hw hc ⟨x,hx,ha⟩
  exact interior_subset (hh hy) hry

variable [T2Space Y] [PreconnectedSpace Y] [Fintype F] [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {p : Plane → Y} {t : F → Triangle}
    {f : X → Y} {label : X → F} {β : F → Plane → X}

theorem count_constant (hp : IsLocalHomeomorphOn p {z | 0 < z.2})
    (ht : ∀ g, LocalProjection μ p (t g).points)
    (hY : SurfaceAtlas Y) (η : F → ℝ) (h : FaceCharts p t f label β)
    (a : SideAtlas t β) (hs : ∀ i, η i = 1 ∨ η i = -1) (hd : Sided p a η)
    {x : Y} (hx : RegularValue p t x) (y : Y) (hy : RegularValue p t y) :
    ∑ i, η i * ((faceFiber f label i y).ncard : ℝ) =
    ∑ i, η i * ((faceFiber f label i x).ncard : ℝ) := by
  have H : Dense {z | RegularValue p t z} := Measure.dense_of_ae (regular_ae μ p t ht)
  have hb : (vertexImages p a).Finite := (finite_range _).union (finite_range _)
  obtain ⟨s⟩ := branches_exist hp
  have HL (z) (hz : z ∉ vertexImages p a) :
      ∃ c, ∀ᶠ b in 𝓝 z, RegularValue p t b → score p t η b = c := by
    letI : ∀ i, Fintype (fiber p (t i).points z) := fun i =>
      ((compact_count μ p (t i).compact (ht i)).1 z).fintype
    exact ⟨_,local_score hp s η h a hs hd z hz⟩
  have he := constant_at_regular H (hY.remove hb) (score p t η) HL
    (regular_off_vertices a hx) hx y (regular_off_vertices a hy) hy
  simpa only [score,regular_count p h hx,regular_count p h hy] using he

end CFMPA.Sharp
