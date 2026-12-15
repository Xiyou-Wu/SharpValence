import Lean_Code.Foundations.Winding.Lift

/-! R2 §4, change of poles on the punctured sphere. The argument lift is
real, not merely a congruence, and handles arbitrary winding. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7.Winding
open scoped unitInterval ComplexConjugate

def imageCenter (c z : ℂ) (s : ℝ) : ℂ :=
  c * conj z / ((Complex.normSq z - s^2 : ℝ) : ℂ)

theorem center_factor (c z : ℂ) {s : ℝ} (hs : 0 ≤ s) (hz : s < ‖z‖) :
    ∃ r : ℝ, 0 < r ∧ imageCenter c z s = (r : ℂ) * (c/z) := by
  have hn := lt_of_le_of_lt hs hz
  have hne := norm_pos_iff.mp hn
  have hp : 0 < Complex.normSq z - s^2 := by rw [Complex.normSq_eq_norm_sq]; nlinarith
  refine ⟨Complex.normSq z / (Complex.normSq z - s^2),
    div_pos (Complex.normSq_pos.mpr hne) hp, ?_⟩
  rw [imageCenter, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self]
  field_simp

theorem inverted_disk {c z w : ℂ} {s : ℝ} (hw : w ≠ 0)
    (hs : 0 ≤ s) (hz : s < ‖z‖) :
    ‖c / w - z‖ < s ↔ ‖w - imageCenter c z s‖ < ‖c‖ * s / (Complex.normSq z - s^2) := by
  let d := Complex.normSq z - s^2
  have hd : 0 < d := by unfold d; rw [Complex.normSq_eq_norm_sq]; nlinarith
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have lhs : c / w - z = (c - z * w) / w := by field_simp
  have rhs : w - imageCenter c z s = (w * (d : ℂ) - c * conj z) / (d : ℂ) := by
    change w - c * conj z / (d : ℂ) = _
    field_simp
  rw [lhs, rhs, norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
    div_lt_iff₀ (norm_pos_iff.mpr hw), div_lt_div_iff_of_pos_right hd,
    ← sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hs (norm_nonneg _)),
    ← sq_lt_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hs),
    mul_pow, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  have hid :
      Complex.normSq (w * (d : ℂ) - c * conj z) - Complex.normSq c * s^2 =
      d * (Complex.normSq (c-z*w) - s^2 * Complex.normSq w) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    simp [d, Complex.normSq_apply]
    ring
  rw [← sub_neg, ← sub_neg (a := Complex.normSq (w * (d : ℂ) - c * conj z)), hid]
  constructor
  · exact mul_neg_of_pos_of_neg hd
  · intro hn
    by_contra! h
    exact (mul_nonneg hd.le h).not_gt hn

theorem reverse_poles {γ : I → ℂ} (hγ : Continuous γ) (hn : ∀ t, γ t ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (r : I → ℝ) (hr : ∀ t, 0 < r t) :
    variation (fun t => (r t : ℂ) * (c / γ (σ t))) = variation γ := by
  obtain ⟨u, hu, he⟩ := path_lift hγ hn
  let g (t : I) := c.arg - u (σ t)
  have hg : Continuous g := continuous_const.sub (hu.comp unitInterval.continuous_symm)
  rw [variation_eq_of_lift hg (by
      intro t
      simp only [g, Real.Angle.coe_sub, he, Complex.arg_real_mul _ (hr t),
        Complex.arg_div_coe_angle hc (hn _)]),
      variation_eq_of_lift hu he]
  simp [g]

end CFMPA.Sharp
