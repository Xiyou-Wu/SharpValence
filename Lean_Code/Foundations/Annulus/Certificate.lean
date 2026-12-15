import Lean_Code.Foundations.Annulus.Conjugate

/-! R1 §4, scalar certificate and the obstruction. The argument for φ uses
the positive coordinate t = exp(h/2). The reduced arctangent at the lower
end of the error estimate is small, so only four alternating terms are used. -/
namespace CFMP7.Annulus
open Real Set
noncomputable section

theorem psi_lt : psi (3/4) < 0.576487 := by
  have hp : log 1.375 < 0.31845374 := by
    refine lt_of_le_of_lt (log_bounds 1.375 (by norm_num) 6).2 ?_
    norm_num [oddSum]
  have hm : 0.47000362 < log 1.6 := by
    refine lt_of_lt_of_le ?_ (log_bounds 1.6 (by norm_num) 6).1
    norm_num [oddSum]
  unfold psi
  rw [show (1:ℝ)+(3/4)/2 = 1.375 by norm_num,
      show (1:ℝ)-(3/4)/2 = (1.6:ℝ)⁻¹ by norm_num, log_inv]
  linarith

theorem xi_lt : xi (3/5) < 0.354786 := by
  have hp : 0.08617769 < log 1.09 := by
    refine lt_of_lt_of_le ?_ (log_bounds 1.09 (by norm_num) 3).1
    norm_num [oddSum]
  have hm : arctan 0.3 < 0.29145680 := by
    refine lt_of_le_of_lt (atan_above (x := 0.3) (by norm_num) 7 (by decide)) ?_
    norm_num [oddSum]
  unfold xi
  rw [show (1:ℝ)+(3/5)^2/4 = 1.09 by norm_num, show ((3:ℝ)/5)/2 = 0.3 by norm_num]
  linarith

private def crit : ℝ := (12 + √399)/15

private theorem crit_interval : 2.13166562 ≤ crit ∧ crit ≤ 2.13166563 := by
  have hp := sqrt_nonneg 399
  have he := sq_sqrt (by norm_num : (0:ℝ) ≤ 399)
  unfold crit
  constructor <;> nlinarith

private theorem crit_positive : 0 < crit := by linarith [crit_interval.1]

private theorem crit_eq : 15*crit^2 - 24*crit - 17 = 0 := by
  unfold crit
  linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 399)]

private def g (t : ℝ) :=
  8*log ((t+t⁻¹)/2) - 6*arctan ((t-t⁻¹)/2) - log t/2

private theorem g_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt g ((15*t^2-24*t-17)/(2*t*(1+t^2))) t := by
  have hi := (hasDerivAt_id' t).inv ht.ne'
  have ha := ((((hasDerivAt_id' t).add hi).div_const 2).log (by simp only [Pi.add_apply, Pi.inv_apply]; positivity)).const_mul 8
  have hb := ((((hasDerivAt_id' t).sub hi).div_const 2).arctan).const_mul 6
  convert (ha.sub hb).sub ((hasDerivAt_log ht.ne').div_const 2) using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.inv_apply]
  field_simp
  ring

private theorem g_min {t : ℝ} (ht : 0 < t) : g crit ≤ g t := by
  have aux : ∀ x : ℝ, 15*x^2 - 24*x - 17 = (x-crit)*(15*x+15*crit-24) := by
    intro x
    linarith [crit_eq]
  rcases le_total crit t with h|h
  · apply increase h
    intro x hx
    have hx0 := lt_of_lt_of_le crit_positive hx.1
    refine ⟨_, g_deriv hx0, div_nonneg ?_ (by positivity)⟩
    rw [aux]
    exact mul_nonneg (sub_nonneg.mpr hx.1) (by linarith [crit_interval.1])
  · have h' := increase h (f := fun z => -g z) (by
      intro x hx
      have hx0 := lt_of_lt_of_le ht hx.1
      refine ⟨_, (g_deriv hx0).neg, neg_nonneg.mpr ?_⟩
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      rw [aux]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (by linarith [crit_interval.1]))
    exact neg_le_neg_iff.mp h'

private theorem g_crit : -2.438263 < g crit := by
  have h1 : 0.26266511 < log 1.30039117 := by
    refine lt_of_lt_of_le ?_ (log_bounds 1.30039117 (by norm_num) 5).1
    norm_num [oddSum]
  have h2 : log 2.13166563 < 0.75690367 := by
    refine lt_of_le_of_lt (log_bounds 2.13166563 (by norm_num) 9).2 ?_
    norm_num [oddSum]
  have h3 : 0.09187618 < arctan 0.09213558 := by
    refine lt_of_lt_of_le ?_ (atan_below (x := 0.09213558) (by norm_num) 4 (by decide))
    norm_num [oddSum]
  obtain ⟨hl,hu⟩ := crit_interval
  have hi := one_div_le_one_div_of_le crit_positive hu
  simp only [one_div] at hi
  have h4 : 1.30039117 ≤ (crit+crit⁻¹)/2 := by linarith
  have h5 : (crit-crit⁻¹)/2 ≤ (1+ -0.09213558)/(1-(1:ℝ)* -0.09213558) := by linarith
  have h6 := arctan_mono h5
  rw [← arctan_add (by norm_num), arctan_one, arctan_neg] at h6
  have h7 := log_le_log (by norm_num) h4
  have h8 := log_le_log crit_positive hu
  unfold g
  linarith [pi_lt_d20]

theorem phi_gt (h : ℝ) : -2.438263 < phi h := by
  refine lt_of_lt_of_le g_crit ?_
  have h' := g_min (exp_pos (h/2))
  unfold g at h'
  rw [← exp_neg, ← cosh_eq, ← sinh_eq, log_exp] at h'
  unfold g phi B alpha
  linarith

theorem certificate (a b : ℝ) :
    0.0739 < margin 0 (phi a) (phi b) (psi (3/4)) (xi (3/5)) ∧
    0.0439 < margin (1/200) (phi a) (phi b) (psi (3/4)) (xi (3/5)) :=
  ⟨margin_zero pi_gt_d6 (lt_min (phi_gt a) (phi_gt b)) psi_lt xi_lt,
    margin_relaxed pi_gt_d6 (lt_min (phi_gt a) (phi_gt b)) psi_lt xi_lt⟩

theorem exclude {ι : Type*} {I : Finset ι} {d μ : ι → ℝ} {X Y : Fin 5 → ℝ}
    {H a b : ℝ} (hμ : ∀ i ∈ I, 0 ≤ μ i ∧ μ i ≤ 0.26)
    (hcost : ∑ i ∈ I, (μ i)^2 ≤ cost)
    (hp : packed I d X Y H a b) (he : projected I d μ X Y H a b (1/200)) : False := by
  have hn := obstruction hcost hp he
    (fun j => radial (by norm_num) (by norm_num) (X j))
    (fun j => angular (3/5) (Y j))
    (fun i hi => radial_insert (hμ i hi).1 (hμ i hi).2 (d i))
  linarith only [hn, (certificate a b).2]

end
end CFMP7.Annulus
