import Lean_Code.Foundations.Descent.FluxStepMarked
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace CFMP7.Descent.LogDisk.Coords
open Real Set Metric MeasureTheory

theorem reconstruct {z : ℂ} (hz : 1 ≤ ‖z‖) : site (log ‖z‖) z.arg = z := by
  apply Complex.ext
  · change exp (log ‖z‖) * cos z.arg = _
    rw [exp_log (zero_lt_one.trans_le hz),Complex.norm_mul_cos_arg]
  · change exp (log ‖z‖) * sin z.arg = _
    rw [exp_log (zero_lt_one.trans_le hz),Complex.norm_mul_sin_arg]

theorem chord (a b : ℝ) : dist (site 0 a) (site 0 b) ^ 2 = 2 - 2 * cos (a-b) := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  simp only [site,exp_zero,one_mul,cos_sub]
  linear_combination sin_sq_add_cos_sq a + sin_sq_add_cos_sq b

theorem compare (x y a b : ℝ) (hx : 1 ≤ exp x) (hy : 1 ≤ exp y) :
    dist (site 0 a) (site 0 b) ≤ dist (site x a) (site y b) := by
  apply le_of_sq_le_sq _ dist_nonneg
  have eq : dist (site x a) (site y b)^2 = (exp x - exp y)^2 +
      exp x * exp y * dist (site 0 a) (site 0 b)^2 := by
    rw [chord,cos_sub,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    simp only [site]
    linear_combination (exp x)^2 * sin_sq_add_cos_sq a + (exp y)^2 * sin_sq_add_cos_sq b
  rw [eq]
  exact le_add_of_nonneg_of_le (sq_nonneg _) (le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy))

theorem phase_bound {a b : ℝ} (small : |a - b| ≤ π) :
    |a - b| ≤ π * dist (site 0 a) (site 0 b) := by
  have bound := cos_le_one_sub_mul_cos_sq small
  have lower := mul_le_mul_of_nonneg_left bound (sq_nonneg π)
  field_simp at lower
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,chord]
  nlinarith only [lower,sq_nonneg (a-b)]

theorem fold_sin (z : ℂ) : sin |z.arg| = |sin z.arg| := by
  have nonneg := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg z.arg) (Complex.abs_arg_le_pi z)
  nth_rw 1 [← abs_of_nonneg nonneg]
  rcases le_total 0 z.arg with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,sin_neg,abs_neg]

theorem fold_bound {z w : ℂ} (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) :
    abs (|z.arg| - |w.arg|) ≤ π * dist z w := by
  have small : abs (|z.arg| - |w.arg|) ≤ π := abs_le.mpr (by
    constructor <;> linarith [Complex.abs_arg_le_pi z,Complex.abs_arg_le_pi w,
      abs_nonneg z.arg,abs_nonneg w.arg])
  apply (phase_bound small).trans
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  have less : dist (site 0 |z.arg|) (site 0 |w.arg|) ≤ dist (site 0 z.arg) (site 0 w.arg) := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [chord,chord,cos_sub,cos_sub,cos_abs,cos_abs,fold_sin,fold_sin,← abs_mul]
    linarith [le_abs_self (sin z.arg * sin w.arg)]
  have le := compare (log ‖z‖) (log ‖w‖) z.arg w.arg
    (by rw [exp_log (zero_lt_one.trans_le hz)]; exact hz)
    (by rw [exp_log (zero_lt_one.trans_le hw)]; exact hw)
  rw [reconstruct hz,reconstruct hw] at le
  exact less.trans le

theorem log_bound {z w : ℂ} (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) :
    |log ‖z‖ - log ‖w‖| ≤ dist z w := by
  have upper (a b : ℂ) (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) : log ‖a‖ - log ‖b‖ ≤ dist a b := by
    have pa := zero_lt_one.trans_le ha
    have pb := zero_lt_one.trans_le hb
    rw [← log_div pa.ne' pb.ne']
    refine (log_le_sub_one_of_pos (div_pos pa pb)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ pb]
    have ne := norm_sub_norm_le a b
    rw [← dist_eq_norm] at ne
    nlinarith [dist_nonneg (x := a) (y := b)]
  have lower := upper w z hw hz
  rw [dist_comm] at lower
  exact abs_le.mpr ⟨by linarith,upper z w hz hw⟩

theorem fold_site (x y : ℝ) (hy : y ∈ Ioc 0 (2*π)) :
    y = |(site x y).arg| ∨ y = 2*π - |(site x y).arg| := by
  have eq : arccos (cos y) = |(site x y).arg| := by
    have pos : 0 < ‖site x y‖ := by rw [site_norm]; exact exp_pos _
    have val := Complex.cos_arg (norm_pos_iff.mp pos)
    rw [site_norm] at val
    change cos (site x y).arg = exp x * cos y / exp x at val
    rw [mul_div_cancel_left₀ _ (exp_pos x).ne'] at val
    rw [← val,← cos_abs (site x y).arg,arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]
  by_cases le : y ≤ π
  · exact .inl ((arccos_cos hy.1.le le).symm.trans eq)
  right
  have alt := arccos_cos (show 0 ≤ 2*π-y by linarith [hy.2]) (by linarith)
  rw [cos_two_pi_sub,eq] at alt
  linarith

theorem horizontal_cover (source : Set ℂ) (value : ℂ → ℝ) :
    mixedH source value ⊆ (Set.range fun z : source => (|z.val.arg|,value z.val)) ∪
      (Set.range fun z : source => (2*π - |z.val.arg|,value z.val)) := by
  rintro ⟨angle,height⟩ ⟨period,x,hx,he⟩
  rcases fold_site x angle period with first|second
  · exact .inl ⟨⟨_,hx⟩,Prod.ext first.symm he⟩
  exact .inr ⟨⟨_,hx⟩,Prod.ext second.symm he⟩

end CFMP7.Descent.LogDisk.Coords
