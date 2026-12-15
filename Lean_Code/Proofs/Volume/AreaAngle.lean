import Lean_Code.Proofs.Volume.AreaMetric

/-! R2 Lemma 7.2. An orientation-preserving local isometry identifies
the differences of directed tangent arguments in the two charts. -/
noncomputable section
namespace CFMPA.HalfPlane
open Real Set MeasureTheory

def asComplex (v : XY) : ℂ := ⟨v.1,v.2⟩
def direction (v : XY) : Real.Angle := Complex.arg (asComplex v)

theorem asComplex_ne {v : XY} (hv : v ≠ 0) : asComplex v ≠ 0 := by
  intro he
  exact hv (Prod.ext (congrArg Complex.re he) (congrArg Complex.im he))

theorem direct_linear {x y : XY} (hx : 0 < x.2) (hy : 0 < y.2)
    (A : XY →L[ℝ] XY) (h : ∀ u v, metricAt y (A u) (A v) = metricAt x u v)
    (hd : 0 < A.det) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v, asComplex (A v) = c * asComplex v := by
  let u := A (1,0)
  let v := A (0,1)
  have he : A.det = u.1*v.2 - v.1*u.2 := by
    change LinearMap.det A.toLinearMap = _
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr,u,v]
  have h1 := h (1,0) (1,0)
  have h2 := h (0,1) (0,1)
  simp only [metricAt,mul_one,mul_zero,zero_add,add_zero] at h1 h2
  have hh := metric_det hx hy A h
  rw [density,density,abs_of_pos hd,mul_one_div] at hh
  have hu : u.1*u.1+u.2*u.2 = A.det := (div_left_inj' (pow_ne_zero 2 hy.ne')).mp (h1.trans hh.symm)
  have hv : v.1*v.1+v.2*v.2 = A.det := (div_left_inj' (pow_ne_zero 2 hy.ne')).mp (h2.trans hh.symm)
  have h3 : v.2 = u.1 := by nlinarith only [hu,hv,he,sq_nonneg (u.2+v.1)]
  have h4 : v.1 = -u.2 := by nlinarith only [hu,hv,he,sq_nonneg (u.1-v.2)]
  refine ⟨asComplex u,Complex.normSq_pos.mp (show 0 < u.1*u.1+u.2*u.2 from hu.trans_gt hd),?_⟩
  intro w
  have hw : A w = w.1 • u + w.2 • v := by
    unfold u v
    rw [← A.map_smul,← A.map_smul,← A.map_add]
    simp
  rw [hw]
  apply Complex.ext <;> simp [asComplex,h3,h4] <;> ring

theorem direct_angle {x y : XY} (hx : 0 < x.2) (hy : 0 < y.2)
    (A : XY →L[ℝ] XY) (h : ∀ u v, metricAt y (A u) (A v) = metricAt x u v)
    (hd : 0 < A.det) {u v : XY} (hu : u ≠ 0) (hv : v ≠ 0) :
    direction (A v) - direction (A u) = direction v - direction u := by
  obtain ⟨c,hc,he⟩ := direct_linear hx hy A h hd
  rw [direction,direction,direction,direction,he,he,
    Complex.arg_mul_coe_angle hc (asComplex_ne hv),
    Complex.arg_mul_coe_angle hc (asComplex_ne hu)]
  abel

theorem IsometricOn.angle {f : XY → XY} {s : Set XY} (hf : IsometricOn f s)
    {x : XY} (hx : x ∈ s) (hd : 0 < (fderiv ℝ f x).det) {u v : XY}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    direction (fderiv ℝ f x v) - direction (fderiv ℝ f x u) = direction v - direction u :=
  direct_angle (hf _ hx).1 (hf _ hx).2.1 _ (hf _ hx).2.2.2 hd hu hv

end CFMPA.HalfPlane
