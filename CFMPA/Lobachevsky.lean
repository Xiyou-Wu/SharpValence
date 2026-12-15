import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! R2 §9. The one-dimensional integral of the regular octahedron. -/
noncomputable section
namespace CFMPA.Oct
open Real MeasureTheory Set

def lobachevsky (u : ℝ) := -∫ s in (0:ℝ)..u, log |2 * sin s|
def term (t : ℝ) := log (2/(1-t^2))/(1+t^2)
def tri (x : ℝ) := log 2 + 2 * log (cos x) - log (cos (2*x))

theorem tan_change {x : ℝ} (h : x ∈ Ioo (0:ℝ) (π/4)) :
    (1/cos x^2) • term (tan x) = tri x := by
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos],by linarith [h.2,pi_pos]⟩
  have hd : 0 < cos (2*x) := cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos],by linarith [h.2]⟩
  have h₁ : 1 + tan x^2 = 1/cos x^2 := by
    rw [tan_eq_sin_div_cos]
    field_simp
    linarith [sin_sq_add_cos_sq x]
  have h₂ : 1 - tan x^2 = cos (2*x)/cos x^2 := by
    rw [tan_eq_sin_div_cos,cos_two_mul']
    field_simp
  rw [term,smul_eq_mul,h₁,h₂,mul_div_cancel₀ _ (by positivity),div_div_eq_mul_div,
    log_div (by positivity) hd.ne',log_mul (by norm_num) (by positivity),log_pow]
  norm_num [tri]

theorem term_eq : (∫ t in (0:ℝ)..1, term t) = ∫ x in (0:ℝ)..(π/4), tri x := by
  have hs : Ioo (0:ℝ) (π/4) ⊆ Ioo (-(π/2)) (π/2) :=
    fun x hx => ⟨by linarith [hx.1,pi_pos],by linarith [hx.2,pi_pos]⟩
  have h0 : (0:ℝ) ∈ Ioo (-(π/2)) (π/2) := by constructor <;> linarith [pi_pos]
  have h4 : π/4 ∈ Ioo (-(π/2)) (π/2) := by constructor <;> linarith [pi_pos]
  have he : tan '' Ioo (0:ℝ) (π/4) = Ioo (0:ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨by simpa using strictMonoOn_tan h0 (hs ht) ht.1,
        by simpa [tan_pi_div_four] using strictMonoOn_tan (hs ht) h4 ht.2⟩
    intro hx
    exact ⟨arctan x,⟨by simpa using arctan_strictMono hx.1,
      by simpa [arctan_one] using arctan_strictMono hx.2⟩,tan_arctan _⟩
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by positivity : 0 ≤ π/4),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,← he,
    integral_image_eq_integral_deriv_smul_of_monotoneOn (f' := fun x => 1/cos x^2)
      measurableSet_Ioo (fun x hx =>
        (hasDerivAt_tan (cos_pos_of_mem_Ioo (hs hx)).ne').hasDerivWithinAt)
      (strictMonoOn_tan.monotoneOn.mono hs)]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hx => tan_change hx)

theorem lambda_fourth :
    lobachevsky (π/4) = -(π/4 * log 2 + ∫ s in (0:ℝ)..(π/4), log (sin s)) := by
  have he : (∫ s in (0:ℝ)..(π/4), log |2 * sin s|) =
      ∫ s in (0:ℝ)..(π/4), log 2 + log (sin s) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le (show (0:ℝ) ≤ π/4 by positivity)] at hx
    rw [log_abs,log_mul (by norm_num) (sin_pos_of_pos_of_lt_pi hx.1
      (by linarith [hx.2,pi_pos])).ne']
  rw [lobachevsky,he,intervalIntegral.integral_add (g := fun s => log (sin s)) intervalIntegrable_const
    intervalIntegrable_log_sin,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem log_lobachevsky :
    4 * (∫ t : ℝ in (0:ℝ)..1, log (2/(1-t^2))/(1+t^2)) = 8 * lobachevsky (π/4) := by
  have hs : (∫ x in (0:ℝ)..(π/4), log (cos x)) =
      (∫ x in π/4..π/2, log (sin x)) := by
    simp [← sin_pi_div_two_sub,intervalIntegral.integral_comp_sub_left
      (fun x => log (sin x)) (π/2),show π/2 - π/4 = π/4 by ring]
  have ht : (∫ x in (0:ℝ)..(π/2), log (cos x)) = -log 2 * π/2 := by
    simp [← sin_pi_div_two_sub,intervalIntegral.integral_comp_sub_left
      (fun x => log (sin x)) (π/2),integral_log_sin_zero_pi_div_two]
  have hw := intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := π/4) (c := π/2) intervalIntegrable_log_sin intervalIntegrable_log_sin
  simp only [Function.comp_apply] at hw
  rw [integral_log_sin_zero_pi_div_two] at hw
  have hi : IntervalIntegrable (fun x => log (cos (2*x))) MeasureTheory.volume 0 (π/4) := by
    simpa [show π/2/2 = π/4 by ring] using
      (intervalIntegrable_log_cos (a := 0) (b := π/2)).comp_mul_left (c := 2)
  change 4 * (∫ t in (0:ℝ)..1, term t) = _
  rw [term_eq,lambda_fourth]
  have hc : IntervalIntegrable (fun x => 2 * log (cos x)) MeasureTheory.volume 0 (π/4) :=
    (intervalIntegrable_log_cos (a := 0) (b := π/4)).const_mul (2:ℝ)
  unfold tri
  rw [intervalIntegral.integral_sub (IntervalIntegrable.add (f := fun _ => log 2) intervalIntegrable_const hc) hi,
    intervalIntegral.integral_add intervalIntegrable_const hc,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul,hs,
    intervalIntegral.integral_comp_mul_left (fun x => log (cos x)) two_ne_zero,
    mul_zero,show 2*(π/4)=π/2 by ring,smul_eq_mul,ht]
  linarith only [hw]

end CFMPA.Oct
