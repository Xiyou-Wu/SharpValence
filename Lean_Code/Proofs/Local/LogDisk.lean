import Lean_Code.Proofs.Local.Sandwich

/-! R2 §6. The logarithmic cylinder uses the argument of a ratio to
compute shortest angular distance. Closed disks are allowed to touch. -/
noncomputable section
namespace CFMPA.Quant
open Real CFMP7.Annulus Metric

def tau (z : ℂ) (r : ℝ) := (log (‖z‖+r)+log (‖z‖-r))/2

variable {c z : ℂ} {r : ℝ}

theorem tau_interval (hr : 0 ≤ r) (hc : r < ‖c‖) :
    tau c r + width ‖c‖ r / 2 = log (‖c‖+r) ∧
    tau c r - width ‖c‖ r / 2 = log (‖c‖-r) := by
  rw [tau,width_eq hr hc]
  constructor <;> ring

theorem tau_formula (hr : 0 ≤ r) (hc : r < ‖c‖) :
    tau c r = log (‖c‖ ^ 2 - r ^ 2)/2 ∧
    exp (tau c r)^2 = ‖c‖^2 - r^2 ∧
    exp (tau c r) * cosh (width ‖c‖ r/2) = ‖c‖ := by
  have hp : 0 < ‖c‖ + r := by linarith
  have hm := sub_pos.mpr hc
  have ht : tau c r = log (‖c‖ ^ 2 - r ^ 2)/2 := by
    rw [sq_sub_sq,log_mul hp.ne' hm.ne',tau]
  refine ⟨ht,?_,?_⟩
  · rw [sq,← exp_add,ht,add_halves,exp_log (by rw [sq_sub_sq]; positivity)]
  have he := tau_interval hr hc
  rw [cosh_eq,mul_div_assoc',mul_add,← exp_add,← exp_add,← sub_eq_add_neg,he.1,he.2,
    exp_log hp,exp_log hm]
  ring

private theorem norm_angle (hz : z ≠ 0) (hc : c ≠ 0) :
    ‖z-c‖^2 = ‖z‖^2 + ‖c‖^2 - 2*‖z‖*‖c‖*cos (z/c).arg := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.cos_arg (div_ne_zero hz hc),
    norm_div,Complex.div_re,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  have z0 := norm_pos_iff.mpr hz
  have c0 := norm_pos_iff.mpr hc
  field_simp
  ring

theorem log_disk_eq (hr : 0 ≤ r) (hc : r < ‖c‖) (hz : z ≠ 0) :
    ‖z-c‖^2-r^2 = 2*‖z‖*exp (tau c r) *
      (cosh (log ‖z‖ - tau c r) - cosh (width ‖c‖ r / 2) * cos (z/c).arg) := by
  obtain ⟨_,he,hf⟩ := tau_formula hr hc
  have z0 := norm_pos_iff.mpr hz
  have eq : 2*‖z‖*exp (tau c r) * cosh (log ‖z‖ - tau c r) =
      ‖z‖^2 + exp (tau c r)^2 := by
    rw [cosh_eq,neg_sub,exp_sub,exp_sub,exp_log z0]
    field_simp
  rw [norm_angle hz (norm_pos_iff.mp (hr.trans_lt hc)),mul_sub,eq,he]
  linear_combination 2*‖z‖ * cos (z/c).arg * hf

theorem disk_bound (hr : 0 < r) (hc : r < ‖c‖) (hz : z ∈ closedBall c r) :
    (log ‖z‖ - tau c r)^2 + (z/c).arg^2 ≤ (width ‖c‖ r / 2)^2 := by
  have h := mem_closedBall.mp hz
  rw [dist_eq_norm] at h
  have z0 : z ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  obtain ⟨ha,hb⟩ := radial_interval hr.le hc hz
  obtain ⟨hu,hv⟩ := tau_interval hr.le hc
  refine sandwich_out (by rw [abs_le];constructor <;> linarith) ((offset hr.le hc hz).trans_lt
    (arctan_lt_pi_div_two _)) ?_
  have eq := log_disk_eq hr.le hc z0
  have b : ‖z-c‖^2 - r^2 ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h _)
  rw [eq] at b
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right b (by have := norm_pos_iff.mpr z0; positivity))

end CFMPA.Quant
