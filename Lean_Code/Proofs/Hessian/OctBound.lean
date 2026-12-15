import Lean_Code.Proofs.Hessian.OctMoments
import Lean_Code.Proofs.KleinMap

/-! A strict lower bound from a slightly smaller octahedron.  The strict
inclusion avoids evaluating the rational density at the ideal vertices. -/
noncomputable section
namespace CFMPA.Oct
open CFMPA.Density Set MeasureTheory Real Filter

private theorem quadratic_le (y : Param) (hy : y ∈ cross 0.995) : quadratic y ≤ rho y := by
  let q := y 0^2 + y 1^2 + y 2^2
  have hn : 0 ≤ q := by unfold q; positivity
  have hq : q < 1 := by
    change |y 0| + |y 1| + |y 2| ≤ 0.995 at hy
    calc q ≤ (|y 0|+|y 1|+|y 2|)^2 := by
           unfold q
           nlinarith [sq_abs (y 0),sq_abs (y 1),sq_abs (y 2),
             mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1)),
             mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 2)),
             mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 2))]
         _ ≤ (0.995 : ℝ)^2 := pow_le_pow_left₀ (by positivity) hy _
         _ < 1 := by norm_num
  change 1 + 2*q ≤ 1/(1-q)^2
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr hq) _)]
  linarith only [mul_nonneg (sq_nonneg q) (show 0 ≤ 3 - 2*q by linarith)]

theorem oct_bound (h : IntegrableOn rho oct) : (2.06:ℝ) < ∫ y in oct, rho y := by
  have sub : cross 0.995 ⊆ oct := fun _ hy => le_trans hy (by norm_num : (0.995:ℝ) ≤ 1)
  have hc : Continuous quadratic := by unfold quadratic; fun_prop
  calc (2.06 : ℝ) < ∫ y in cross 0.995, quadratic y := by
         rw [quadratic_moment _ (by norm_num)]
         norm_num
       _ ≤ ∫ y in cross 0.995, rho y :=
         setIntegral_mono_on (hc.continuousOn.integrableOn_compact (cross_compact _))
           (h.mono_set sub) (cross_compact _).measurableSet quadratic_le
       _ ≤ _ := setIntegral_mono_set h
         (Eventually.of_forall fun y => by change 0 ≤ rho y; unfold rho; positivity)
         (Eventually.of_forall sub)

theorem v8_bound : (2.06:ℝ) < v8 := by
  rw [v8_eq]
  exact oct_bound rho_integrable

end CFMPA.Oct
