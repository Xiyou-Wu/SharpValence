import Lean_Code.Proofs.Volume.GaussBonnet
import Mathlib.MeasureTheory.Function.Jacobian

/-! R2 Lemma 7.2. A local isometry written in arbitrary target
half-plane coordinates preserves area. No orientation is assumed. -/
noncomputable section
namespace CFMPA.HalfPlane
open Real Set MeasureTheory

abbrev XY := ℝ × ℝ

def metricAt (z u v : XY) := (u.1*v.1 + u.2*v.2) / z.2^2

theorem metric_det {x y : XY} (hx : 0 < x.2) (hy : 0 < y.2)
    (A : XY →L[ℝ] XY) (h : ∀ u v, metricAt y (A u) (A v) = metricAt x u v) :
    |A.det| * density y = density x := by
  let u := A (1,0)
  let v := A (0,1)
  have he : A.det = u.1*v.2 - v.1*u.2 := by
    change LinearMap.det A.toLinearMap = _
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr,u,v]
  have hu := h (1,0) (1,0)
  have hv := h (0,1) (0,1)
  have huv := h (1,0) (0,1)
  simp only [metricAt,mul_one,mul_zero,zero_add,add_zero,zero_div,
    div_eq_zero_iff,pow_ne_zero _ hy.ne',or_false] at hu hv huv
  rw [he]
  refine (sq_eq_sq₀ (by unfold density; positivity) (by unfold density; positivity)).mp ?_
  rw [mul_pow,sq_abs]
  calc _ = ((u.1*u.1+u.2*u.2)/y.2^2) * ((v.1*v.1+v.2*v.2)/y.2^2) -
              ((u.1*v.1+u.2*v.2)/y.2^2)^2 := by unfold density; ring
       _ = _ := by
         unfold u v density
         rw [hu,hv,huv]
         ring

def IsometricOn (f : XY → XY) (U : Set XY) :=
  ∀ x ∈ U, 0 < x.2 ∧ 0 < (f x).2 ∧ DifferentiableAt ℝ f x ∧
    ∀ u v, metricAt (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) = metricAt x u v

theorem isometry_area {s : Set XY} {f : XY → XY} (hs : MeasurableSet s)
    (hf : IsometricOn f s) (hi : InjOn f s) : hyperbolic (f '' s) = hyperbolic s := by
  letI : (volume : Measure XY).IsAddHaarMeasure := inferInstanceAs
    (((volume : Measure ℝ).prod volume).IsAddHaarMeasure)
  rw [hyperbolic,withDensity_apply',withDensity_apply',
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun x hx => (hf x hx).2.2.1.hasFDerivAt.hasFDerivWithinAt) hi]
  refine setLIntegral_congr_fun hs fun x hx => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _),
    metric_det (hf x hx).1 (hf x hx).2.1 _ (hf x hx).2.2.2]

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [T2Space Y] [OpensMeasurableSpace Y]

def IsometricProjection (μ : Measure Y) (p : XY → Y) (s : Set XY) :=
  ∀ x ∈ s, ∃ (u : Set XY) (V : Set Y) (q : Y → XY),
    IsOpen u ∧ x ∈ u ∧ ContinuousOn p u ∧ InjOn p u ∧ MapsTo p u V ∧
    InjOn q V ∧ (∀ t ⊆ V, MeasurableSet t → μ t = hyperbolic (q '' t)) ∧
    IsometricOn (q ∘ p) u

theorem IsometricProjection.local_area {μ : Measure Y} {p : XY → Y} {s : Set XY}
    (h : IsometricProjection μ p s) : LocalProjection μ p s := by
  intro x hx
  obtain ⟨u,V,q,ho,hx,hc,hi,ht,hq,hv,hh⟩ := h x hx
  refine ⟨u,ho,hx,hi,fun t htu hm => ?_⟩
  have he := hm.image_of_continuousOn_injOn (hc.mono htu) (hi.mono htu)
  refine ⟨he,?_⟩
  rw [hv _ (image_subset_iff.mpr (ht.mono_left htu)) he,← image_comp]
  exact isometry_area hm (fun z hz => hh z (htu hz)) ((hq.comp hi ht).mono htu)

end CFMPA.HalfPlane
