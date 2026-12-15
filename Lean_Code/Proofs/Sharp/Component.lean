import Lean_Code.Proofs.Sharp.UniformRadius

/-! A connected patch downstairs lifts inside a single chosen component
of the preimage of one copy of the double. -/
noncomputable section
namespace CFMPA.Development
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Metric

structure Sheet {Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    (i : Y → Z) (p : Model → Z) (r : ℝ) (C : Set H) : Prop where
  iso : Isometry i
  pos : 0 < r
  full : ∀ x, Good r x p
  base : ∃ a : H, p (identifyH a) ∈ range i ∧
    C = connectedComponentIn ((p ∘ identifyH) ⁻¹' range i) a
  small : ∀ y : Y, ∃ t : ℝ, 0 < t ∧ ∀ s, 0 < s → s < t → IsPreconnected (ball y s)

namespace Sheet
variable {Y Z : Type} [MetricSpace Y] [MetricSpace Z] {i : Y → Z} {p : Model → Z}
    {r : ℝ} {C : Set H} (S : Sheet i p r C)
include S

theorem sub : C ⊆ (p ∘ identifyH) ⁻¹' range i := by
  obtain ⟨a,_,rfl⟩ := S.base
  exact connectedComponentIn_subset _ _

theorem connected : IsConnected C := by
  obtain ⟨a,ha,rfl⟩ := S.base
  exact ⟨⟨a,mem_connectedComponentIn ha⟩,isPreconnected_connectedComponentIn⟩

theorem closed [CompactSpace Y] : IsClosed C := by
  obtain ⟨a,ha,rfl⟩ := S.base
  have H := (isCompact_range S.iso.continuous).isClosed.preimage
    ((Good.continuous S.pos S.full).comp identifyH_continuous)
  rw [connectedComponentIn_eq_image (show a ∈ (p ∘ identifyH) ⁻¹' range i from ha)]
  exact H.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

theorem patch {x : Model} (hx : x.pt ∈ C) {U : Set Y} (hu : IsPreconnected U)
    (hU : i '' U ⊆ ball (p x) r) (hx' : p x ∈ i '' U)
    {w : Model} (hw : w ∈ ball x r) (hw' : p w ∈ i '' U) : w.pt ∈ C := by
  letI : Nonempty Model := ⟨x⟩
  let ψ := Function.invFunOn p (ball x r) ∘ i
  have hm {y} (hy : y ∈ U) : ψ y ∈ ball x r :=
    (S.full x).1.surjOn.mapsTo_invFunOn (hU (mem_image_of_mem i hy))
  have he {y} (hy : y ∈ U) : p (ψ y) = i y :=
    (S.full x).1.invOn_invFunOn.2 (hU (mem_image_of_mem i hy))
  have hψ : ContinuousOn ψ U := by
    refine Metric.continuousOn_iff.mpr fun y hy ε hε => ⟨ε,hε,?_⟩
    intro z hz h
    rw [← (S.full x).2 _ (hm hz) _ (hm hy),he hz,he hy,S.iso.dist_eq]
    exact h
  have contained {v} (h : v ∈ ball x r) (h' : p v ∈ i '' U) :
      v.pt ∈ (Model.pt ∘ ψ) '' U := by
    obtain ⟨y,hy,hy'⟩ := h'
    exact ⟨y,hy,congrArg Model.pt ((S.full x).1.injOn (hm hy) h ((he hy).trans hy'))⟩
  have hc := hu.image (Model.pt ∘ ψ) (model_inverse.comp_continuousOn hψ)
  have hsub : (Model.pt ∘ ψ) '' U ⊆ (p ∘ identifyH) ⁻¹' range i := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,(he hy).symm⟩
  obtain ⟨a,_,hC⟩ := S.base
  rw [hC] at hx ⊢
  rw [connectedComponentIn_eq hx]
  exact hc.subset_connectedComponentIn (contained (mem_ball_self S.pos) hx') hsub
    (contained hw hw')

theorem radius (y : Y) : ∃ s : ℝ, 0 < s ∧ 3*s < r ∧ IsPreconnected (ball y (2*s)) := by
  obtain ⟨t,ht,h⟩ := S.small y
  have h₀ := S.pos
  have h₁ := lt_min h₀ ht
  have h₂ := min_le_left r t
  have h₃ := min_le_right r t
  exact ⟨min r t / 4,by positivity,by linarith,h _ (by positivity) (by linarith)⟩

theorem move {x : Model} (hx : x.pt ∈ C) {y : Y} {s : ℝ}
    (hs : 0 < s) (h : 3*s < r) (hu : IsPreconnected (ball y (2*s)))
    (hy : dist (p x) (i y) < s) {w : Model} (hw : dist w x < s)
    (hw' : p w ∈ range i) : w.pt ∈ C := by
  obtain ⟨z,hz⟩ := S.sub hx
  change i z = p x at hz
  obtain ⟨v,hv⟩ := hw'
  have hwx : w ∈ ball x r := mem_ball.mpr (by linarith)
  refine S.patch hx hu ?_ ⟨z,?_,hz⟩ hwx ⟨v,?_,hv⟩
  · rintro _ ⟨u,hu,rfl⟩
    rw [mem_ball]
    apply (dist_triangle _ (i y) _).trans_lt
    rw [S.iso.dist_eq,dist_comm (i y)]
    rw [mem_ball] at hu
    linarith
  · rw [mem_ball,← S.iso.dist_eq,hz]
    linarith
  rw [mem_ball,← S.iso.dist_eq,hv]
  apply (dist_triangle _ (p x) _).trans_lt
  rw [(S.full x).2 w hwx x (mem_ball_self S.pos)]
  linarith

theorem relative {z : H} (hz : z ∈ C) :
    ∀ᶠ w in 𝓝 z, p (identifyH w) ∈ range i → w ∈ C := by
  obtain ⟨y,hy⟩ := S.sub hz
  obtain ⟨s,hs,h,hu⟩ := S.radius y
  filter_upwards [identifyH_continuous.continuousAt (ball_mem_nhds (identifyH z) hs)]
    with w hw
  exact S.move (x := identifyH z) hz hs h hu
    (by change i y = p (identifyH z) at hy; rw [hy,dist_self]; exact hs) (w := identifyH w) hw

end Sheet
end CFMPA.Development
