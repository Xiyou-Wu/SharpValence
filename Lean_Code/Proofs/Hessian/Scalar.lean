import Lean_Code.Proofs.Hessian.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Analytic.OfScalars

/-! R2 §8: analytic kernels in the squared variables. The last kernel is
constructed by analytic local inversion of the squared sine series. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real FormalMultilinearSeries Topology

private def coeff (k n : ℕ) : ℝ := ((Nat.factorial (2*n+k) : ℝ))⁻¹

private theorem series (k : ℕ) :
    HasFPowerSeriesAt (ofScalarsSum (coeff k)) (ofScalars ℝ (coeff k)) 0 := by
  apply HasFPowerSeriesOnBall.hasFPowerSeriesAt
  apply FormalMultilinearSeries.hasFPowerSeriesOnBall
  refine lt_of_lt_of_le (by norm_num : (0 : ENNReal) < (↑(1 : NNReal) : ENNReal))
    ((ofScalars ℝ (coeff k)).le_radius_of_bound 1 ?_)
  intro n
  have hn : (1 : ℝ) ≤ Nat.factorial (2*n+k) := by exact_mod_cast Nat.factorial_pos _
  rw [ofScalars_norm]
  simp [coeff, inv_le_one_of_one_le₀ hn]

def C : ℝ → ℝ := ofScalarsSum (coeff 0)
def U : ℝ → ℝ := ofScalarsSum (coeff 1)

@[simp] theorem C_zero : C 0 = 1 := by norm_num [C, coeff]
@[simp] theorem U_zero : U 0 = 1 := by norm_num [U, coeff]

theorem C_analytic : AnalyticAt ℝ C 0 := (series 0).analyticAt
theorem U_analytic : AnalyticAt ℝ U 0 := (series 1).analyticAt
theorem C_deriv : HasDerivAt C (1/2) 0 := by
  simpa [C, ofScalars_apply_eq, coeff, Nat.factorial] using (series 0).hasDerivAt
theorem U_deriv : HasDerivAt U (1/6) 0 := by
  simpa [U, ofScalars_apply_eq, coeff, Nat.factorial] using (series 1).hasDerivAt

theorem C_sq (x : ℝ) : C (x^2) = cosh x := by
  rw [C, ofScalars_sum_eq, Real.cosh_eq_tsum]
  exact tsum_congr fun n => by simp only [coeff, smul_eq_mul, pow_mul, Nat.add_zero]; ring

theorem U_sq (x : ℝ) : x * U (x^2) = sinh x := by
  rw [U, ofScalars_sum_eq, Real.sinh_eq_tsum, ← tsum_mul_left]
  exact tsum_congr fun n => by simp only [coeff, smul_eq_mul, pow_succ, pow_mul]; ring

theorem U_neg_sq (x : ℝ) : x * U (-(x^2)) = sin x := by
  rw [U, ofScalars_sum_eq, Real.sin_eq_tsum, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [neg_pow]; simp only [coeff, smul_eq_mul, pow_succ, pow_mul]; ring

private def ψ (t : ℝ) := t * U (-t)^2

private theorem ψ_analytic : AnalyticAt ℝ ψ 0 := by
  have hu : AnalyticAt ℝ (fun t : ℝ => U (-t)) 0 :=
    (show AnalyticAt ℝ U (-(0 : ℝ)) by simpa using U_analytic).comp
      (f := fun t => -t) (analyticAt_id.neg)
  exact analyticAt_id.fun_mul (hu.pow 2)

private theorem ψ_deriv : deriv ψ 0 = 1 := by
  have h : HasDerivAt (fun t : ℝ => U (-t)) ((1/6) * (-1)) 0 :=
    U_deriv.comp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)
  simpa [ψ, Function.comp_def] using ((hasDerivAt_id' (0 : ℝ)).mul (h.pow 2)).deriv

private theorem ψ_nonzero : deriv ψ 0 ≠ 0 := ψ_deriv ▸ one_ne_zero

private def arc := ψ_analytic.hasStrictDerivAt.localInverse _ _ _ ψ_nonzero

private theorem arc_eq : ∀ᶠ t in 𝓝 (0 : ℝ), arc (ψ t) = t :=
  ψ_analytic.hasStrictDerivAt.eventually_left_inverse ψ_nonzero

@[simp] private theorem arc_zero : arc 0 = 0 := by simpa [ψ] using arc_eq.self_of_nhds

private theorem arc_analytic : AnalyticAt ℝ arc 0 := by
  have h : AnalyticAt ℝ arc (ψ 0) := ψ_analytic.analyticAt_localInverse ψ_nonzero
  simpa [ψ] using h

private theorem arc_deriv : HasDerivAt arc 1 0 := by
  have h : HasDerivAt arc (deriv ψ 0)⁻¹ (ψ 0) :=
    (ψ_analytic.hasStrictDerivAt.to_localInverse ψ_nonzero).hasDerivAt
  rw [ψ_deriv, inv_one] at h
  simpa [ψ] using h

def V (t : ℝ) := (U (-arc t))⁻¹

@[simp] theorem V_zero : V 0 = 1 := by simp [V]
theorem V_analytic : AnalyticAt ℝ V 0 := by
  have hu : AnalyticAt ℝ (fun t => U (-arc t)) 0 :=
    (show AnalyticAt ℝ U (-arc 0) by simpa using U_analytic).comp
      (f := fun t => -arc t) arc_analytic.neg
  exact hu.inv (by simp)

theorem V_deriv : HasDerivAt V (1/6) 0 := by
  have h : HasDerivAt (fun t => U (-arc t)) ((1/6) * (-1)) 0 :=
    U_deriv.comp_of_eq 0 arc_deriv.neg (by simp)
  simpa [V] using h.fun_inv (by simp)

theorem V_sin : ∀ᶠ x in 𝓝 (0 : ℝ), sin x * V ((sin x)^2) = x := by
  have h : Tendsto (fun x : ℝ => x^2) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0 : ℝ))).pow 2 |>.tendsto
  have hu : ∀ᶠ x in 𝓝 (0 : ℝ), U (-(x^2)) ≠ 0 := by
    have hh : ContinuousAt (fun x : ℝ => U (-(x^2))) 0 :=
      (show ContinuousAt U (-((0 : ℝ)^2)) by simpa using U_analytic.continuousAt).comp
        (f := fun x => -(x^2)) (by fun_prop)
    exact hh.eventually_ne (by simp)
  filter_upwards [h.eventually arc_eq, hu] with x hx hx'
  have he : sin x ^ 2 = ψ (x^2) := by rw [← U_neg_sq, mul_pow, ψ]
  rw [V, he, hx, ← U_neg_sq, mul_assoc, mul_inv_cancel₀ hx', mul_one]

end CFMPA.Hessian
