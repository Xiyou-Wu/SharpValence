import Lean_Code.Foundations.Annulus.Series
import Lean_Code.Foundations.Annulus.Data
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! R1 §4. Pointwise Euclidean disk projections in one concentric chart.
Angles here are local offsets from a disk's center ray. Only differences
*within that disk* are taken, never a global principal value difference. -/
namespace CFMP7.Annulus
open Real Metric
noncomputable section

def width (R r : ℝ) : ℝ := log ((R+r)/(R-r))

theorem width_eq {R r : ℝ} (hr : 0 ≤ r) (h : r < R) :
    width R r = log (R+r) - log (R-r) :=
  log_div (by linarith) (by linarith)

theorem width_nonneg {R r : ℝ} (hr : 0 ≤ r) (h : r < R) : 0 ≤ width R r := by
  rw [width_eq hr h]
  exact sub_nonneg.mpr (log_le_log (by linarith) (by linarith))

theorem width_tanh {R r : ℝ} (hr : 0 ≤ r) (h : r < R) :
    tanh (width R r/2) = r/R := by
  have hR : 0 < R := by linarith
  have hm : 0 < R-r := by linarith
  have hp : 0 < R+r := by linarith
  let x := width R r/2
  have he : exp x ^ 2 = (R+r)/(R-r) := by
    rw [sq, ← exp_add, show x+x = width R r by unfold x; ring, width, exp_log (div_pos hp hm)]
  have he' := (eq_div_iff hm.ne').mp he
  change tanh x = _
  rw [tanh_eq, exp_neg]
  have hx := exp_pos x
  field_simp
  linarith

theorem width_alpha {R r : ℝ} (hr : 0 ≤ r) (h : r < R) :
    alpha (width R r) = arcsin (r/R) := by
  rw [alpha, arctan_eq_arcsin, ← cosh_sq', sqrt_sq (cosh_pos _).le,
    ← tanh_eq_sinh_div_cosh, width_tanh hr h]

theorem width_B {R r : ℝ} (hr : 0 ≤ r) (h : r < R) :
    2 * B (width R r) = -log (1 - (r/R)^2) := by
  let x := width R r/2
  have hc := cosh_pos x
  have hs : 1 - (r/R)^2 = (cosh x ^ 2)⁻¹ := by
    rw [← width_tanh hr h, tanh_eq_sinh_div_cosh]
    change 1 - (sinh x / cosh x)^2 = _
    field_simp
    linarith [cosh_sq_sub_sinh_sq x]
  rw [hs, log_inv, log_pow, neg_neg]
  norm_num [B,x]

theorem alpha_le_half {d : ℝ} (hd : 0 ≤ d) : 2*alpha d ≤ d := by
  have hu := increase (show 0 ≤ d/2 by linarith) (f := fun x => x-arctan (sinh x)) (by
    intro x _
    have hs : HasDerivAt sinh (cosh x) x := by
      have hh := ((hasDerivAt_exp x).sub (hasDerivAt_id' x).neg.exp).div_const 2
      rw [show sinh = fun t => (exp t - exp (-t)) / 2 by ext t; rw [sinh_eq]]
      simpa only [Pi.neg_apply, Pi.sub_apply, cosh_eq, mul_neg_one, sub_neg_eq_add] using hh
    refine ⟨_, (hasDerivAt_id' x).sub hs.arctan, sub_nonneg.mpr ?_⟩
    rw [← cosh_sq', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [cosh_pos x, cosh_sq_sub_sinh_sq x, sq_nonneg (sinh x)])
  simp only [sinh_zero, arctan_zero, sub_zero, sub_nonneg] at hu
  unfold alpha
  linarith

private theorem unit_offset {u : ℂ} {s : ℝ} (hs : s < 1) (hu : ‖u-1‖ ≤ s) :
    |u.arg| ≤ arcsin s := by
  have hr : 0 < u.re := by
    have hu' := Complex.abs_re_le_norm (u-1)
    rw [Complex.sub_re, Complex.one_re] at hu'
    linarith [(abs_le.mp (hu'.trans hu)).1]
  have hn : 0 < ‖u‖ := lt_of_lt_of_le hr (Complex.re_le_norm _)
  have he : u.im^2 ≤ ‖u-1‖^2 * ‖u‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero]
    nlinarith only [sq_nonneg (u.re*u.re + u.im*u.im - u.re)]
  have hu' : |u.im / ‖u‖| ≤ s := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hn.le)
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow]
    exact he
  rw [Complex.arg, if_pos hr.le, abs_le]
  exact ⟨by rw [← arcsin_neg]; exact arcsin_le_arcsin (abs_le.mp hu').1,
    arcsin_le_arcsin (abs_le.mp hu').2⟩

theorem offset {c z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : r < ‖c‖)
    (hz : z ∈ closedBall c r) : |(z/c).arg| ≤ alpha (width ‖c‖ r) := by
  have hc := lt_of_le_of_lt hr h
  rw [width_alpha hr h]
  apply unit_offset ((div_lt_one hc).mpr h)
  rw [← div_self (norm_pos_iff.mp hc), ← sub_div, norm_div]
  exact div_le_div_of_nonneg_right (by rw [← dist_eq_norm]; exact mem_closedBall.mp hz) hc.le

theorem radial_interval {c z : ℂ} {r : ℝ} (_hr : 0 ≤ r) (h : r < ‖c‖)
    (hz : z ∈ closedBall c r) :
    log (‖c‖-r) ≤ log ‖z‖ ∧ log ‖z‖ ≤ log (‖c‖+r) := by
  have hz' := mem_closedBall.mp hz
  rw [dist_eq_norm] at hz'
  obtain ⟨hl,hu⟩ := abs_le.mp ((abs_norm_sub_norm_le z c).trans hz')
  constructor <;> apply log_le_log <;> linarith

theorem disk_step {c z w : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : r < ‖c‖)
    (hz : z ∈ closedBall c r) (hw : w ∈ closedBall c r) :
    |log ‖z‖ - log ‖w‖| ≤ width ‖c‖ r ∧
    |(z/c).arg - (w/c).arg| ≤ 2*alpha (width ‖c‖ r) ∧
    2*alpha (width ‖c‖ r) ≤ width ‖c‖ r := by
  refine ⟨?_, ?_, alpha_le_half (width_nonneg hr h)⟩
  · obtain ⟨hzl,hzu⟩ := radial_interval hr h hz
    obtain ⟨hwl,hwu⟩ := radial_interval hr h hw
    rw [width_eq hr h, abs_le]
    constructor <;> linarith
  · linarith [abs_sub (z/c).arg (w/c).arg, offset hr h hz, offset hr h hw]

end
end CFMP7.Annulus
