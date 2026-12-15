import Lean_Code.Proofs.Global.Projective

/-! Hyperbolic chart transitions preserve the measured volume of every
measurable subpiece on which the homogeneous coordinates are finite. -/
noncomputable section
namespace CFMPA.Density.Transport
open CFMP7 CFMP7.Realization Filter Topology MeasureTheory Real
open scoped Classical

variable {A B : Realization.Gram} {M : Mat} {s : Set Param}

def Match (A B : Realization.Gram) (M : Mat) : Prop :=
  Matrix.of A.g = M.transpose * Matrix.of B.g * M

theorem q_chart (h : Match A B M) {p : Param} (hp : mass M p ≠ 0) :
    q A p = mass M p ^ 2 * q B (chart M p) := by
  have he : form A (point p) (point p) = form B (image M p) (image M p) := by
    rw [form_matrix,form_matrix,h,Matrix.mul_assoc,← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,← Matrix.mulVec_mulVec]
    rfl
  rw [q,q,he,← chart_eq M p hp]
  change -form B (scale _ _) (scale _ _) = _
  rw [form_scale,sq]
  ring

theorem delta_chart (h : Match A B M) :
    Frame.Δ (Frame.slots A) = M.det ^ 2 * Frame.Δ (Frame.slots B) := by
  have he := congrArg Matrix.det h
  rw [Frame.gram_det,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Frame.gram_det] at he
  linarith

theorem density_chart (h : Match A B M) {p : Param} (hp : mass M p ≠ 0) :
    |(differential M p).det| • density B (chart M p) = density A p := by
  rw [det_chart M p hp,smul_eq_mul,density,density,delta_chart h,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,q_chart h hp,
    abs_div,abs_of_pos (show 0 < mass M p ^ 4 from by positivity)]
  ring

theorem chart_injective (hu : IsUnit M) (hn : ∀ p ∈ s, mass M p ≠ 0) :
    Set.InjOn (chart M) s := by
  intro p hp z hz he
  have he' : mass M z • point p = mass M p • point z := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    rw [Matrix.mulVec_smul,Matrix.mulVec_smul]
    change mass M z • image M p = mass M p • image M z
    rw [← chart_eq M p (hn p hp),← chart_eq M z (hn z hz),he,smul_comm]
  have hs : mass M p = mass M z := by
    have hh := congrArg total he'
    simpa only [total,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,point_total,mul_one] using hh.symm
  rw [hs] at he'
  ext i
  have hh := congrFun he' i.succ
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,Oct.point_succ,Oct.point_succ] at hh
  exact mul_left_cancel₀ (hn z hz) hh

theorem image_meas (hs : MeasurableSet s) (hu : IsUnit M) (hn : ∀ p ∈ s, mass M p ≠ 0) :
    MeasurableSet (chart M '' s) :=
  measurable_image_of_fderivWithin hs
    (fun p hp => (diff_chart M p (hn p hp)).hasFDerivAt.hasFDerivWithinAt)
    (chart_injective hu hn)

theorem transport (h : Match A B M) (hs : MeasurableSet s)
    (hu : IsUnit M) (hn : ∀ p ∈ s, mass M p ≠ 0) :
    (∫ p in chart M '' s, density B p) = ∫ p in s, density A p := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume hs
    (fun p hp => (diff_chart M p (hn p hp)).hasFDerivAt.hasFDerivWithinAt)
    (chart_injective hu hn)]
  exact setIntegral_congr_fun hs fun p hp => density_chart h (hn p hp)

end CFMPA.Density.Transport
