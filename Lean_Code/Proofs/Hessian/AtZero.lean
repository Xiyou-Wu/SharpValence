import Lean_Code.Proofs.Hessian.Matrices
import Lean_Code.Proofs.Hessian.Taylor

/-! R2 1964–1992. The origin Gram matrix and its trace formula;
the scalar series for cosh in squared coordinates has infinite radius. -/
noncomputable section
namespace CFMPA.Hessian
open Real CFMP7 CFMP7.Cell FormalMultilinearSeries Set

theorem C_entire : AnalyticOnNhd ℝ C univ := by
  let c : ℕ → ℝ := fun n => ((Nat.factorial (2*n) : ℝ))⁻¹
  let p := ofScalars ℝ c
  have hr : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm ?_
    intro r
    refine (hasSum_cosh (√(r:ℝ))).summable.congr fun n => ?_
    rw [pow_mul,sq_sqrt r.coe_nonneg,ofScalars_norm,Real.norm_eq_abs]
    have hn : 0 ≤ c n := by unfold c; positivity
    rw [abs_of_nonneg hn]
    unfold c
    ring
  have h := (p.hasFPowerSeriesOnBall (by rw [hr]; simp)).analyticOnNhd
  rw [hr,Metric.eball_top] at h
  exact h

def ones : M4 := Matrix.of fun _ _ => 1

theorem gram_origin : lengthGram 0 = (2:ℝ) • (1:M4) - ones := by
  ext i j
  by_cases h : i = j
  · subst j
    norm_num [ones,gram_diag]
  norm_num [gram_entry 0 i j h,ones,Matrix.one_apply,h]

set_option maxHeartbeats 600000 in
theorem inverse_origin : dualGram 0 = (1/2:ℝ) • (1:M4) - (1/4:ℝ) • ones := by
  rw [dualGram,gram_origin]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [Matrix.mul_apply,Fin.sum_univ_succ,ones,Matrix.one_apply] <;> norm_num

def sqGram (y : Six) := Gram.matrix (C (y 0)) (C (y 1)) (C (y 2))
  (C (y 3)) (C (y 4)) (C (y 5))

set_option maxHeartbeats 600000 in
theorem trace_origin (y : Six) : Matrix.trace (dualGram 0 * (sqGram y - lengthGram 0)) =
    ((C (y 0)-1)+(C (y 1)-1)+(C (y 2)-1)+(C (y 3)-1)+(C (y 4)-1)+(C (y 5)-1))/2 := by
  rw [inverse_origin,gram_origin]
  simp +decide [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,ones,Matrix.one_apply,sqGram,Gram.matrix]
  ring

theorem trace_deriv (v : Six) :
    HasDerivAt (fun t : ℝ => Matrix.trace (dualGram 0 * (sqGram (t • v) - lengthGram 0)))
      ((∑ i, v i)/4) 0 := by
  simp_rw [trace_origin]
  have h (i : Fin 6) : HasDerivAt (fun t : ℝ => C ((t • v) i) - 1) (v i / 2) 0 := by
    have hh := (hasDerivAt_id' (0 : ℝ)).mul_const (v i)
    convert (C_deriv.comp_of_eq 0 hh (by simp)).sub_const 1 using 1
    ring
  convert ((((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)).add (h 5)).div_const 2 using 1
  rw [show (∑ i, v i) = v 0 + (v 1 + (v 2 + (v 3 + (v 4 + v 5)))) from by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl]
  ring

end CFMPA.Hessian
