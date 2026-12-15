import Lean_Code.Proofs.Local.LogDisk

/-! R2 §6, equation (separation). A short segment in the universal
strip would yield a point in both open disks. -/
noncomputable section
namespace CFMPA.Quant
open Real CFMP7.Annulus Metric

def polar (c : ℂ) (t w : ℝ) :=
  ((exp t / ‖c‖ : ℝ) : ℂ) * Complex.exp (w * Complex.I) * c

variable {c z : ℂ} {r s : ℝ}

theorem polar_norm (hc : c ≠ 0) (t w : ℝ) : ‖polar c t w‖ = exp t := by
  have hp := norm_pos_iff.mpr hc
  rw [polar,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hp.ne']

theorem polar_cos (hc : c ≠ 0) (t w : ℝ) : cos (polar c t w / c).arg = cos w := by
  have hp := norm_pos_iff.mpr hc
  rw [polar,mul_div_cancel_right₀ _ hc,Complex.arg_real_mul _ (by positivity),
    Complex.cos_arg (Complex.exp_ne_zero _),Complex.norm_exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I_re,div_one]

theorem polar_shift (hc : c ≠ 0) (hz : z ≠ 0) (t w : ℝ) :
    polar c t w = polar z t (w + (c/z).arg) := by
  have H := Complex.norm_mul_exp_arg_mul_I (c/z)
  rw [norm_div,Complex.ofReal_div] at H
  have ec : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
  have ez : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have e' : Complex.exp (((c/z).arg : ℂ) * Complex.I) = (c/z) / (‖c‖ / (‖z‖ : ℂ)) :=
    (eq_div_iff (div_ne_zero ec ez)).mpr ((mul_comm _ _).trans H)
  unfold polar
  rw [Complex.ofReal_add,add_mul,Complex.exp_add,e',Complex.ofReal_div,Complex.ofReal_div]
  field_simp

theorem halfwidth_pos (hr : 0 < r) (hc : r < ‖c‖) : 0 < width ‖c‖ r / 2 := by
  rw [width_eq hr.le hc]
  exact half_pos (sub_pos.mpr (log_lt_log (by linarith) (by linarith)))

theorem polar_mem (hr : 0 < r) (hc : r < ‖c‖) {t w : ℝ}
    (h : (t-tau c r)^2 + w^2 < spread (width ‖c‖ r / 2)^2) :
    polar c t w ∈ ball c r := by
  have c0 := norm_pos_iff.mp (hr.trans hc)
  have z0 := (polar_norm c0 t w).symm ▸ exp_pos t
  have e := log_disk_eq hr.le hc (norm_pos_iff.mp (show 0 < ‖polar c t w‖ from z0))
  rw [polar_norm c0,log_exp,polar_cos c0] at e
  have H := sandwich_in (halfwidth_pos hr hc) h
  have he := e.trans_lt (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr H))
  rw [mem_ball,dist_eq_norm]
  nlinarith [norm_nonneg (polar c t w-c)]

theorem separation (hr : 0 < r) (hs : 0 < s) (hc : r < ‖c‖) (hz : s < ‖z‖)
    (dis : Disjoint (ball c r) (ball z s)) :
    (spread (width ‖c‖ r / 2) + spread (width ‖z‖ s / 2)) ^ 2 ≤
      (tau c r - tau z s) ^ 2 + (c/z).arg ^ 2 := by
  let a := spread (width ‖c‖ r / 2)
  let b := spread (width ‖z‖ s / 2)
  have ha : 0 < a := spread_positive (halfwidth_pos hr hc)
  have hb : 0 < b := spread_positive (halfwidth_pos hs hz)
  let u := tau c r - tau z s
  let v := (c/z).arg
  let t := tau c r - a/(a+b)*u
  let w := -(a/(a+b)*v)
  by_contra! h
  change u^2 + v^2 < (a+b)^2 at h
  have scaled {k : ℝ} (hk : 0 < k) : (k/(a+b)*u)^2 + (k/(a+b)*v)^2 < k^2 := by
    rw [mul_pow,mul_pow,← mul_add,div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left h (by positivity)
  have hc' : polar c t w ∈ ball c r := by
    apply polar_mem hr hc
    rw [show t-tau c r = -(a/(a+b)*u) by unfold t;ring,neg_sq]
    unfold w
    rw [neg_sq]
    exact scaled ha
  have hz' : polar c t w ∈ ball z s := by
    rw [polar_shift (norm_pos_iff.mp (hr.trans hc)) (norm_pos_iff.mp (hs.trans hz))]
    apply polar_mem hs hz
    rw [show t-tau z s = b/(a+b)*u by unfold t u; field_simp; ring,
        show w+(c/z).arg = b/(a+b)*v by unfold w v; field_simp; ring]
    exact scaled hb
  exact Set.disjoint_left.mp dis hc' hz'

end CFMPA.Quant
