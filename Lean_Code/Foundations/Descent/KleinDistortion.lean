import Lean_Code.Foundations.Descent.KleinMetric

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Real
noncomputable section

private theorem cosh_exp_compare (t : ℝ) (ht : 0 ≤ t) :
    cosh t ≤ exp t ∧ exp t ≤ 2*cosh t := by
  rw [cosh_eq]
  have h := exp_le_exp.mpr (by linarith : -t ≤ t)
  constructor <;> linarith [exp_pos (-t)]

private theorem cosh_exp_diff (t : ℝ) :
    (exp t-1)^2 = 2*(cosh t - 1)*exp t := by
  rw [cosh_eq,exp_neg]
  field_simp
  ring

theorem cosh_dilate {u v C : ℝ} {N : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : v ≤ N*u) (hc : cosh u ≤ C) :
    cosh v - 1 ≤ ((2*C)^N * N)^2 * (2*C) * (cosh u-1) := by
  have hp := (cosh_exp_compare u hu).2.trans (by linarith : 2*cosh u ≤ 2*C)
  have he : exp v ≤ (2*C)^N := by
    have hh := exp_le_exp.mpr h
    rw [exp_nat_mul] at hh
    exact hh.trans (pow_le_pow_left₀ (exp_pos _).le hp N)
  have h₁ : exp v - 1 ≤ (2*C)^N * N * (exp u - 1) := by
    have hv' : exp v - 1 ≤ exp v * v := by
      have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-v)) (exp_pos v).le
      rw [← exp_add,neg_add_cancel,exp_zero] at hh
      linarith
    have hu' : v ≤ N*(exp u - 1) := h.trans
      (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp u]) (by positivity))
    rw [mul_assoc]
    exact hv'.trans (mul_le_mul he hu' hv ((exp_pos _).le.trans he))
  have h₂ := pow_le_pow_left₀ (by linarith [add_one_le_exp v] : 0 ≤ exp v-1) h₁ 2
  rw [mul_pow,cosh_exp_diff,cosh_exp_diff] at h₂
  have pos (t : ℝ) : 0 ≤ cosh t - 1 := by
    have hh := sq_nonneg (exp t-1)
    rw [cosh_exp_diff] at hh
    linarith [nonneg_of_mul_nonneg_left hh (exp_pos _)]
  have hp' := pos u
  have hh := pos v
  have hv' : 1 ≤ exp v := by linarith [add_one_le_exp v]
  have h' := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ ((2*C)^N * N)^2 * (cosh u-1) by positivity)
  linarith [mul_le_mul_of_nonneg_left hv' hh]

variable {d : H → H → ℝ} {f : H → H} {K : Set H}

theorem image_growth (hd : Distance d) {x a : H} {N : ℕ}
    (h : d x a ≤ N * d (f x) (f a)) :
    x.val 0 ≤ (2*a.val 0*(8*(f a).val 0)^N) * ((f x).val 0)^N := by
  have ha := a.property.2
  have hx := (cosh_exp_compare (d x a) (hd x a).1).1
  have hh : exp (d (f x) (f a)) ≤ 8*(f a).val 0*(f x).val 0 := by
    linarith [(cosh_exp_compare _ (hd (f x) (f a)).1).2,(height_cosh hd (f x) (f a)).2]
  have he := exp_le_exp.mpr h
  rw [exp_nat_mul] at he
  have h₁ := (hx.trans he).trans (pow_le_pow_left₀ (exp_pos _).le hh N)
  rw [mul_pow] at h₁
  rw [mul_assoc (2*a.val 0)]
  exact (height_cosh hd x a).1.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))

end
end CFMP7.Descent.Rigidity
