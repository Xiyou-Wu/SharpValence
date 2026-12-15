import Lean_Code.Foundations.Annulus.Disk
import Mathlib.Analysis.Complex.CauchyIntegral

/-! R1 §4. The angular integral uses Cauchy's formula on 2c/z − 1,
rather than interchanging two infinite series. The radial integral
then follows from a continuous primitive on the entire compact interval. -/
namespace CFMP7.Annulus
open Real Metric MeasureTheory Set
noncomputable section

private theorem mean_holomorphic {c : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hd : ∀ z ∈ closedBall c r, DifferentiableAt ℂ f z) :
    (∫ θ in 0..2*π, f (circleMap c r θ)) = 2*π*f c := by
  have hc : ContinuousOn f (closedBall c r) :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have he := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    hr countable_empty hc (fun z hz => hd z (ball_subset_closedBall hz.1))
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← intervalIntegral.integral_const_mul]
  convert he using 1
  · apply intervalIntegral.integral_congr
    intro θ _
    simp only [deriv_circleMap, smul_eq_mul, ← circleMap_sub_center c]
    have hn := sub_ne_zero.mpr (circleMap_ne_center hr.ne' (c := c) (θ := θ))
    field_simp
  · rw [smul_eq_mul]
    ring

private theorem nonzero_of_inside {c z : ℂ} {r : ℝ} (h : r < ‖c‖)
    (hz : z ∈ closedBall c r) : z ≠ 0 := by
  rintro rfl
  simp only [mem_closedBall, dist_zero_left] at hz
  linarith

theorem angular_integral {c : ℂ} {r : ℝ} (hr : 0 < r) (h : r < ‖c‖) :
    (∫ θ in 0..2*π, (‖circleMap c r θ‖^2)⁻¹) = 2*π/(‖c‖^2-r^2) := by
  let f : ℂ → ℂ := fun z => 2*c/z-1
  have hc : c ≠ 0 := norm_pos_iff.mp (hr.trans h)
  have he : f c = 1 := by unfold f; field_simp; ring
  have hd : ∀ z ∈ closedBall c r, DifferentiableAt ℂ f z :=
    fun z hz => ((differentiableAt_const _).div (differentiableAt_id) (nonzero_of_inside h hz)).sub_const 1
  have hmean := mean_holomorphic hr hd
  rw [he, mul_one] at hmean
  have hcont : ContinuousOn f (sphere c r) :=
    fun z hz => (hd z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun θ => f (circleMap c r θ)) volume 0 (2*π) :=
    ContinuousOn.circleIntegrable hr.le hcont
  have hav := Complex.reCLM.intervalIntegral_comp_comm hint
  rw [hmean] at hav
  have hp : 0 < ‖c‖^2 - r^2 := by nlinarith
  rw [eq_div_iff hp.ne', ← intervalIntegral.integral_mul_const]
  convert hav using 1
  · apply intervalIntegral.integral_congr
    intro θ _
    let z := circleMap c r θ
    have hz : z ≠ 0 := nonzero_of_inside h (circleMap_mem_closedBall c hr.le θ)
    have hz' : ‖z-c‖ = r := by
      rw [← dist_eq_norm]; exact mem_sphere.mp (circleMap_mem_sphere c hr.le θ)
    have hn := norm_pos_iff.mpr hz
    change (‖z‖^2)⁻¹ * (‖c‖^2 - r^2) = (2*c/z-1).re
    rw [← hz', Complex.sub_re, Complex.one_re, Complex.div_re, Complex.normSq_eq_norm_sq]
    field_simp
    norm_num [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
    ring
  · simp

theorem radial_integral {R r : ℝ} (hr : 0 ≤ r) (h : r < R) :
    (∫ t in 0..r, t*(2*π/(R^2-t^2))) = 2*π*B (width R r) := by
  let F : ℝ → ℝ := fun t => -π * log (R^2-t^2)
  have hp : ∀ t ∈ uIcc 0 r, 0 < R^2-t^2 := by
    rw [uIcc_of_le hr]
    exact fun t ht => by nlinarith [ht.1,ht.2]
  have hd : ∀ t ∈ uIcc 0 r, HasDerivAt F (t*(2*π/(R^2-t^2))) t := by
    intro t ht
    convert ((((hasDerivAt_pow 2 t).const_sub (R^2)).log (hp t ht).ne').const_mul (-π)) using 1
    norm_num
    ring
  have hi : IntervalIntegrable (fun t => t*(2*π/(R^2-t^2))) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_id.mul (continuousOn_const.div
      (continuousOn_const.sub (continuousOn_id.pow 2)) fun t ht => (hp t ht).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hw := width_B hr h
  have hR : 0 < R := by linarith
  rw [show 1-(r/R)^2 = (R^2-r^2)/R^2 by field_simp,
    log_div (by nlinarith) (by positivity)] at hw
  unfold F
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  linarith [congrArg (fun z => π*z) hw]

theorem disk_area {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : r < ‖c‖) :
    (∫ t in 0..r, t * (∫ θ in 0..2*π, (‖circleMap c t θ‖^2)⁻¹)) = 2*π*B (width ‖c‖ r) := by
  rw [← radial_integral hr h, intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hr]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [angular_integral ht.1 (lt_of_le_of_lt ht.2 h)]

end
end CFMP7.Annulus
