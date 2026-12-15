import Lean_Code.Proofs.Hessian.Rays
import Lean_Code.Proofs.Lobachevsky
import Lean_Code.Proofs.Global.Potential

/-! R2 §9. Exact normalization of octahedral volume and covolume via
two applications of Fubini to the transformed integrable density. -/
noncomputable section
namespace CFMPA.Oct
open CFMPA.Density Set MeasureTheory Real

private def projected (y : Flux.Slice) :=
  ∫ s : ℝ, northSet.indicator ray (Flux.line 2 y s)
private def outside (t : ℝ) :=
  (Ioo (-1:ℝ) 1).indicator (fun z => logTerm z/2) t

private theorem projected_int : Integrable projected := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 2).symm
  exact (he.integrable_comp_of_integrable
    (ray_int.integrable_indicator north_meas)).integral_prod_right

private theorem projected_eval (u t : ℝ) : projected ![u,t] =
    if t ∈ Ioo (-1:ℝ) 1 then (Ioc (0:ℝ) 1).indicator (sectionRate t) u else 0 := by
  have hm (s : ℝ) : Flux.line 2 ![u,t] s ∈ northSet ↔
      u ∈ Ioc (0:ℝ) 1 ∧ t ∈ Ioo (-1:ℝ) 1 ∧ s ∈ Ioc (0:ℝ) (roof u) := by
    have hu : Flux.line 2 ![u,t] s 0 = u := Flux.line_other _ _ _ 0
    have ht : Flux.line 2 ![u,t] s 1 = t := Flux.line_other _ _ _ 1
    simp only [northSet,mem_setOf_eq,hu,ht,Flux.line_i]
  unfold projected
  by_cases ht : t ∈ Ioo (-1:ℝ) 1
  · rw [if_pos ht]
    by_cases hu : u ∈ Ioc (0:ℝ) 1
    · rw [Set.indicator_of_mem hu,← ray_eval ht hu,← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with s
      have he : ray (Flux.line 2 ![u,t] s) = radial u t s := rfl
      simp only [Set.indicator,hm,hu,ht,true_and,he]
      split_ifs <;> rfl
    simp [Set.indicator,hm,hu]
  simp [Set.indicator,hm,ht]

private theorem horizontal (t : ℝ) : (∫ u : ℝ, projected ![u,t]) = outside t := by
  by_cases ht : t ∈ Ioo (-1:ℝ) 1
  · simp only [projected_eval,if_pos ht,outside,Set.indicator_of_mem ht,
      integral_indicator measurableSet_Ioc,section_eval ht]
  simp [projected_eval,outside,ht]

private theorem outer :
    Integrable outside ∧ v8 = 4 * ∫ t : ℝ, outside t := by
  have hm := (volume_preserving_finTwoArrow ℝ).symm
  have hg := hm.integrable_comp_of_integrable projected_int
  have he : (fun t : ℝ => ∫ u : ℝ, projected ![u,t]) = outside := funext horizontal
  rw [← he]
  refine ⟨hg.integral_prod_right,?_⟩
  rw [v8_ray,← integral_indicator north_meas,
    Flux.by_lines 2 (ray_int.integrable_indicator north_meas)]
  exact congrArg (fun u : ℝ => 4*u)
    ((hm.integral_comp' projected).symm.trans (integral_prod_symm _ hg))

private theorem log_int : IntegrableOn logTerm (Icc (-1:ℝ) 1) := by
  have hh : IntegrableOn (fun t => logTerm t/2) (Ioo (-1:ℝ) 1) :=
    (integrable_indicator_iff measurableSet_Ioo).mp outer.1
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  simpa using hh.mul_const 2

theorem log_term_integrable :
    IntegrableOn (fun t : ℝ => log (2/(1-t^2))/(1+t^2)) (Icc (0:ℝ) 1) :=
  log_int.mono_set (Icc_subset_Icc (by norm_num) le_rfl)

theorem v8_integral :
    v8 = 4 * ∫ t : ℝ in (0:ℝ)..1, log (2/(1-t^2))/(1+t^2) := by
  have hl : IntervalIntegrable logTerm volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 0)).mpr
      (log_int.mono_set (Icc_subset_Icc le_rfl zero_le_one))
  have hr : IntervalIntegrable logTerm volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr log_term_integrable
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := 1) logTerm
  simp only [logTerm,neg_sq,neg_zero] at he
  rw [outer.2]
  unfold outside
  rw [integral_indicator measurableSet_Ioo,integral_div,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals hl hr]
  unfold logTerm
  rw [← he]
  ring

theorem v8_lobachevsky : v8 = 8 * lobachevsky (π/4) :=
  v8_integral.trans log_lobachevsky

theorem cov_lobachevsky : Global.cov (2*v8) 0 = 16 * lobachevsky (π/4) := by
  rw [Global.cov_zero,v8_lobachevsky]
  ring

end CFMPA.Oct
