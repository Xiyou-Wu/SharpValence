import Lean_Code.Foundations.Annulus.Disk
import Lean_Code.Proofs.Quant.Groups
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! R2 §6. The logarithmic disk sandwiched between two Euclidean
disks. Compare changes of log cosh and −log cos with the respective
increments of x²/2 to avoid differentiation at a zero radius. -/
noncomputable section
namespace CFMPA.Quant
open Real CFMP7.Annulus

private theorem cos_pos_of_nonneg_of_lt_pi_div_two {x : ℝ} (h : 0 ≤ x) (h' : x < π/2) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h'⟩

theorem log_cos_diff {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < π/2) :
    (v^2-u^2)/2 ≤ log (cos u) - log (cos v) := by
  have H := increase huv (f := fun t => -log (cos t) - t^2/2) (by
    intro x hx
    have hc := cos_pos_of_nonneg_of_lt_pi_div_two (hu.trans hx.1) (hx.2.trans_lt hv)
    refine ⟨_,((hasDerivAt_cos x).log hc.ne').neg.sub ((hasDerivAt_pow 2 x).div_const 2),?_⟩
    have h := le_tan (hu.trans hx.1) (hx.2.trans_lt hv)
    rw [tan_eq_sin_div_cos] at h
    norm_num
    simpa [neg_div] using h)
  dsimp at H
  linarith

theorem log_cosh_diff {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    log (cosh v) - log (cosh u) ≤ (v^2-u^2)/2 := by
  have H := increase huv (f := fun t => t^2/2 - log (cosh t)) (by
    intro x hx
    have h := increase (hu.trans hx.1) (f := fun t => t*cosh t - sinh t) (by
      intro t ht
      refine ⟨_,((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t),?_⟩
      have hh : 0 ≤ sinh t := by
        rcases ht.1.eq_or_lt with e|e
        · rw [← e,sinh_zero]
        exact (sinh_pos_iff.mpr e).le
      simpa using mul_nonneg ht.1 hh)
    norm_num at h
    refine ⟨_,((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_cosh x).log
      (cosh_pos x).ne'),?_⟩
    norm_num
    linarith [(div_le_iff₀ (cosh_pos x)).mpr h])
  dsimp at H
  linarith

theorem spread_cos (h : ℝ) : cos (spread h) = (cosh h)⁻¹ := by
  rw [spread,cos_arctan,← cosh_sq',sqrt_sq (cosh_pos h).le,one_div]

theorem spread_positive {h : ℝ} (hh : 0 < h) : 0 < spread h :=
  arctan_pos.mpr (sinh_pos_iff.mpr hh)

theorem sandwich_in {u w h : ℝ} (hh : 0 < h) (hd : u^2+w^2 < spread h ^ 2) :
    cosh u < cosh h * cos w := by
  have hw : |w| < spread h := by
    nlinarith [sq_abs w,abs_nonneg w,spread_positive hh,sq_nonneg u]
  have hw' : spread h < π/2 := arctan_lt_pi_div_two _
  have f := log_cos_diff (abs_nonneg _) hw.le hw'
  rw [sq_abs,cos_abs,spread_cos,log_inv] at f
  have g := log_cosh_diff (le_refl 0) (abs_nonneg u)
  rw [sq_abs,cosh_abs,cosh_zero,log_one] at g
  have hc := cos_pos_of_nonneg_of_lt_pi_div_two (abs_nonneg w) (hw.trans hw')
  rw [cos_abs] at hc
  by_contra! hle
  have E := log_le_log (mul_pos (cosh_pos h) hc) hle
  rw [log_mul (cosh_pos _).ne' hc.ne'] at E
  linarith

theorem sandwich_out {u w h : ℝ} (hu : |u| ≤ h) (hw : |w| < π/2)
    (hd : cosh u ≤ cosh h * cos w) : u^2+w^2 ≤ h^2 := by
  have f := log_cos_diff (le_refl 0) (abs_nonneg w) hw
  rw [sq_abs,cos_abs,cos_zero,log_one] at f
  have g := log_cosh_diff (abs_nonneg _) hu
  rw [sq_abs,cosh_abs] at g
  have hc := cos_pos_of_nonneg_of_lt_pi_div_two (abs_nonneg w) hw
  rw [cos_abs] at hc
  have E := log_le_log (cosh_pos _) hd
  rw [log_mul (cosh_pos _).ne' hc.ne'] at E
  linarith

end CFMPA.Quant
