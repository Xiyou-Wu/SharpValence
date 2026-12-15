import Lean_Code.Proofs.Global.Line
import Lean_Code.Proofs.Sharp.FTC

/-! Conservative extended angle form. On open rectangles inside the positive
orthant, the mixed derivatives are absolutely integrable by domination by
the pure derivatives. Fubini and the one-dimensional exceptional-value FTC
then compute the boundary circulation, allowing degeneracy inside and
nonnegative lengths on the boundary. -/
noncomputable section
namespace CFMPA.Global
open CFMP7.Cell CFMPA.Hessian Set MeasureTheory Real
open scoped Classical

private abbrev μ : Measure ℝ := volume.restrict (Ioc 0 1)

private theorem inner_mem : ∀ᵐ t ∂μ, t ∈ Ioo (0 : ℝ) 1 := by
  have he : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)),
    ae_restrict_of_ae (s := Ioc (0 : ℝ) 1) he] with t ht he
  exact ⟨ht.1,ht.2.lt_of_ne he⟩

private theorem inner_eq (x v w : Six)
    (hp : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < (x + t • w) i)
    (hi : Integrable (fun t : ℝ => J (x + t • w) v w) μ) :
    (∫ t, J (x + t • w) v w ∂μ) = evalAngle (x + w) v - evalAngle x v := by
  let U := {t : ℝ | x + t • w ∈ domain}
  let f := fun t : ℝ => evalAngle (x + t • w) v
  let g := fun t : ℝ => J (x + t • w) v w
  let levels := fun p : Fin 6 → Bool => ∑ i, v i * (if p i then π else 0)
  let s := (finite_range levels).toFinset
  have hc : Continuous (fun t : ℝ => x + t • w) := by fun_prop
  have hz : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ U → g t = 0 ∧ f t ∈ s := by
    intro t ht he
    refine ⟨if_neg he, ?_⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun i => decide (angle (x + t • w) i = π), ?_⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    have hb : ¬ ∀ i, angle (x + t • w) i ∈ Ioo 0 π := fun h => he ⟨hp t ht,h⟩
    rcases Local.degenerate (hp t ht) hb i with h|h
    · simp [h, Real.pi_pos.ne]
    · simp [h]
  have h := Sharp.finite_exception_integral (f := f) (g := g) s U (open_domain.preimage hc)
    ((eval_cont v).comp hc).continuousOn (fun t _ ht => J_line_deriv x v w ht) hz
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi)
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  simpa only [f,g,zero_smul,one_smul,add_zero] using h

private theorem diag (x v w : Six)
    (hp : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      ∀ i, 0 < (x + s • v + t • w) i) :
    Integrable (fun p : ℝ × ℝ => J (x + p.1 • v + p.2 • w) w w) (μ.prod μ) := by
  have hm := (J_meas w w).comp
    (show Continuous (fun p : ℝ × ℝ => x + p.1 • v + p.2 • w) by fun_prop).measurable
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact .of_forall fun s => J_line_integrable (x + s • v) w
  have hc : Continuous (fun s : ℝ => evalAngle (x + s • v + w) w - evalAngle (x + s • v) w) :=
    ((eval_cont w).comp (by fun_prop)).sub ((eval_cont w).comp (by fun_prop))
  refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr ?_
  filter_upwards [inner_mem] with s hs
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (J_nonneg _ _)]
  exact (inner_eq (x + s • v) w w (hp s hs) (J_line_integrable _ _)).symm

private theorem side (x v w : Six)
    (hp : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      ∀ i, 0 < (x + s • v + t • w) i)
    (hi : Integrable (fun p : ℝ × ℝ => J (x + p.1 • v + p.2 • w) v w) (μ.prod μ)) :
    (∫ s, ∫ t, J (x + s • v + t • w) v w ∂μ ∂μ) = work (x+w) v - work x v := by
  unfold work
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  have hc (z : Six) : Integrable (fun s : ℝ => evalAngle (z + s • v) v) μ :=
    ((eval_cont v).comp (show Continuous (fun s : ℝ => z + s • v) by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← integral_sub (hc (x+w)) (hc x)]
  apply integral_congr_ae
  filter_upwards [inner_mem,hi.prod_right_ae] with s hs hi'
  exact (inner_eq (x + s • v) v w (hp s hs) hi').trans (by rw [add_right_comm])

theorem rectangle : RectangleRule := by
  intro x v w hp
  have hq : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1,
      ∀ i, 0 < (x + t • w + s • v) i := by
    intro t ht s hs
    rw [add_right_comm]
    exact hp s hs t ht
  have hv : Integrable (fun p : ℝ × ℝ => J (x + p.1 • v + p.2 • w) v v) (μ.prod μ) := by
    simpa only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,add_right_comm x (_ • w)]
      using (diag x w v hq).swap
  have hm := (J_meas v w).comp
    (show Continuous (fun p : ℝ × ℝ => x + p.1 • v + p.2 • w) by fun_prop).measurable
  have hi : Integrable (fun p : ℝ × ℝ => J (x + p.1 • v + p.2 • w) v w) (μ.prod μ) :=
    (hv.add (diag x v w hp)).mono' hm.aestronglyMeasurable (.of_forall fun _ => J_bound _ _ _)
  have he (s t : ℝ) : J (x + s • v + t • w) v w = J (x + t • w + s • v) w v := by
    rw [add_right_comm,J_symm]
  have hi' : Integrable (fun p : ℝ × ℝ => J (x + p.1 • w + p.2 • v) w v) (μ.prod μ) := by
    simpa only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,he] using hi.swap
  have hh := integral_integral_swap (μ := μ) (ν := μ)
    (f := fun s t : ℝ => J (x + s • v + t • w) v w) hi
  rw [side x v w hp hi] at hh
  simp only [he,side x w v hq hi'] at hh
  linarith

theorem work_lower {x y : Six} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    angleForm x (y - x) ≤ work x (y - x) := by
  let v := y - x
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i) : 0 < (x + t • v) i := by
    change 0 < x i + t * (y i - x i)
    rcases ht.1.eq_or_lt with he|hl
    · rw [← he, zero_mul, add_zero]; exact hx i
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (hx i).le, mul_pos hl (hy i)]
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      angleForm x v ≤ evalAngle (x + t • v) v := by
    rcases ht.1.eq_or_lt with h|h
    · rw [← h,zero_smul,add_zero,angleForm_apply]; exact le_rfl
    have hh := inner_eq x (t • v) (t • v) (fun u hu => by
      rw [smul_smul]
      exact hp _ ⟨mul_nonneg hu.1.le h.le, mul_le_one₀ hu.2.le h.le ht.2⟩)
        (J_line_integrable _ _)
    have hpos : 0 ≤ evalAngle (x + t • v) (t • v) - evalAngle x (t • v) :=
      hh ▸ integral_nonneg (fun _ => J_nonneg _ _)
    have hscale (z : Six) : evalAngle z (t • v) = t * evalAngle z v := by
      simp [evalAngle,Finset.mul_sum,mul_assoc]
    rw [hscale,hscale] at hpos
    rw [angleForm_apply]
    exact (mul_le_mul_iff_right₀ h).mp (sub_nonneg.mp hpos)
  have hc : Continuous (fun t : ℝ => evalAngle (x + t • v) v) :=
    (eval_cont v).comp (by fun_prop)
  simpa only [intervalIntegral.integral_const, sub_zero,one_smul] using
    (intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => angleForm x v)
      zero_le_one intervalIntegrable_const (hc.intervalIntegrable _ _) he)

end CFMPA.Global
