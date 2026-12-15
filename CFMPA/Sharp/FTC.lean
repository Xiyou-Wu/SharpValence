import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace CFMPA.Sharp
open MeasureTheory Set Filter Topology

/-! FTC with finitely many exceptional *values*. There need not be finitely
many exceptional points, and ordinary points may attain exceptional values.
We smooth the range by making a primitive constant around each bad level. -/

variable (s : Finset ℝ)
private def obstruction (y : ℝ) : ℝ := ∏ z ∈ s, (y - z)

private theorem obstruction_ne (y : ℝ) : obstruction s y ≠ 0 ↔ y ∉ s := by
  simp [obstruction, Finset.prod_ne_zero_iff, sub_ne_zero]

private def weight (n : ℕ) (y : ℝ) : ℝ :=
  min 1 (max 0 ((n : ℝ) * |obstruction s y| - 1))

private theorem continuous_weight (n : ℕ) : Continuous (weight s n) := by
  unfold weight obstruction
  fun_prop

private theorem weight_norm (n : ℕ) (y : ℝ) : ‖weight s n y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_min (by norm_num) ((by norm_num : (-1:ℝ) ≤ 0).trans (le_max_left _ _)),
    min_le_left _ _⟩

private theorem weight_limit {y : ℝ} (hy : y ∉ s) :
    ∀ᶠ n in atTop, weight s n y = 1 := by
  have hp := abs_pos.mpr ((obstruction_ne s y).mpr hy)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 / |obstruction s y|))] with n hn
  have h := (div_le_iff₀ hp).mp hn
  exact min_eq_left (le_trans (by linarith : 1 ≤ (n:ℝ) * |obstruction s y| - 1)
    (le_max_right _ _))

private def prim (n : ℕ) (y : ℝ) : ℝ := ∫ z in (0 : ℝ)..y, weight s n z

private theorem prim_deriv (n : ℕ) (y : ℝ) :
    HasDerivAt (prim s n) (weight s n y) y :=
  ((continuous_weight s n).integral_hasStrictDerivAt 0 y).hasDerivAt

private theorem prim_flat (n : ℕ) {y : ℝ} (hy : y ∈ s) :
    ∀ᶠ z in 𝓝 y, prim s n z = prim s n y := by
  have h0 : obstruction s y = 0 := by
    by_contra h
    exact (obstruction_ne s y).mp h hy
  have h : ∀ᶠ z in 𝓝 y, weight s n z = 0 := by
    have hc : Continuous (fun z => (n : ℝ) * |obstruction s z|) := by
      unfold obstruction
      fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (show (n : ℝ) * |obstruction s y| < 1 by simp [h0]))] with z hz
    unfold weight
    rw [max_eq_left (sub_nonpos.mpr hz.le), min_eq_right zero_le_one]
  obtain ⟨⟨a,b⟩,⟨hay,hyb⟩,he⟩ := (nhds_basis_Ioo y).eventually_iff.mp h
  filter_upwards [Ioo_mem_nhds hay hyb] with z hz
  apply sub_eq_zero.mp
  rw [prim, prim, intervalIntegral.integral_interval_sub_left
    ((continuous_weight s n).intervalIntegrable _ _)
    ((continuous_weight s n).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_, intervalIntegral.integral_zero]
  intro w hw
  exact he ⟨(lt_min hay hz.1).trans_le hw.1, hw.2.trans_lt (max_lt hyb hz.2)⟩

private theorem prim_limit (y : ℝ) : Tendsto (fun n => prim s n y) atTop (𝓝 y) := by
  have h : Tendsto (fun n => ∫ z in (0:ℝ)..y, weight s n z) atTop
      (𝓝 (∫ _ in (0:ℝ)..y, (1:ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 1) (.of_forall fun n => (continuous_weight s n).aestronglyMeasurable)
      (.of_forall fun n => ae_of_all _ fun z _ => weight_norm s n z)
      intervalIntegrable_const ?_
    have hn : ∀ᵐ z : ℝ, z ∉ s := by
      rw [ae_iff]
      simpa using s.finite_toSet.measure_zero volume
    filter_upwards [hn] with z hz _
    exact tendsto_nhds_of_eventually_eq (weight_limit s hz)
  simpa [prim] using h

private theorem derivative_zero_ae_level (f g : ℝ → ℝ) (y : ℝ) :
    ∀ᵐ x : ℝ, f x = y → HasDerivAt f (g x) x → g x = 0 := by
  let S := {x | f x = y}
  have hh : ∀ᵐ x : ℝ, x ∈ S → 𝓝[S ∩ Ioi x] x ≠ ⊥ := by
    rw [ae_iff]
    simpa using (countable_setOf_isolated_right_within (s := S)).measure_zero volume
  filter_upwards [hh] with x hx hxy hd
  letI : (𝓝[S ∩ Ioi x] x).NeBot := ⟨hx hxy⟩
  have hl : 𝓝[S ∩ Ioi x] x ≤ 𝓝[≠] x :=
    nhdsWithin_mono _ fun _ hz => ne_of_gt hz.2
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left hl) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzy : f z = y := hz.1
  simp [slope_def_field, hzy, hxy]

/-- The non-differentiability set can be a continuum. Its image is
finite. The derivative may be nonzero at regular preimages of bad levels. -/
theorem finite_exception_integral {f g : ℝ → ℝ} (U : Set ℝ) (_ho : IsOpen U)
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, x ∈ U → HasDerivAt f (g x) x)
    (hz : ∀ x ∈ Ioo (0:ℝ) 1, x ∉ U → g x = 0 ∧ f x ∈ s)
    (hi : IntervalIntegrable g volume 0 1) :
    (∫ x in (0 : ℝ)..1, g x) = f 1 - f 0 := by
  let G (n : ℕ) (x : ℝ) := weight s n (f x) * g x
  have hint (n : ℕ) : IntervalIntegrable (G n) volume 0 1 := by
    refine hi.continuousOn_mul (g := weight s n ∘ f) ?_
    rw [uIcc_of_le zero_le_one]
    exact (continuous_weight s n).comp_continuousOn hc
  have hFTC (n : ℕ) : (∫ x in (0 : ℝ)..1, G n x) = prim s n (f 1) - prim s n (f 0) := by
    have cp : Continuous (prim s n) := continuous_iff_continuousAt.mpr fun y =>
      (prim_deriv s n y).continuousAt
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (cp.comp_continuousOn hc) ?_ (hint n)
    intro x hx
    by_cases h : x ∈ U
    · exact (prim_deriv s n (f x)).comp x (hd x hx h)
    · obtain ⟨hg,hf⟩ := hz x hx h
      have hcx := hc.continuousAt (Icc_mem_nhds hx.1 hx.2)
      simp only [G, hg, mul_zero]
      exact (hasDerivAt_const x (prim s n (f x))).congr_of_eventuallyEq
        (hcx.eventually (prim_flat s n hf))
  have hder : ∀ᵐ x : ℝ, ∀ y : ↥s, f x = y.val → HasDerivAt f (g x) x → g x = 0 :=
    ae_all_iff.mpr fun y => derivative_zero_ae_level f g y
  have he : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
  have hl : Tendsto (fun n => ∫ x in (0:ℝ)..1, G n x) atTop
      (𝓝 (∫ x in (0:ℝ)..1, g x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖g x‖) (.of_forall fun n => (hint n).aestronglyMeasurable_restrict_uIoc)
      (.of_forall fun n => ae_of_all _ fun x _ => ?_) hi.norm ?_
    · simp only [G, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (weight_norm s n (f x))
    · filter_upwards [hder, he] with x hx he hmem
      rw [uIoc_of_le zero_le_one] at hmem
      have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 he⟩
      apply tendsto_nhds_of_eventually_eq
      by_cases h : f x ∈ s
      · have hg : g x = 0 := by
          by_cases hu : x ∈ U
          · exact hx ⟨f x,h⟩ rfl (hd x hx' hu)
          · exact (hz x hx' hu).1
        exact .of_forall fun n => by simp [G,hg]
      · filter_upwards [weight_limit s h] with n hn
        simp [G,hn]
  exact tendsto_nhds_unique_of_eventuallyEq hl
    ((prim_limit s (f 1)).sub (prim_limit s (f 0))) (.of_forall hFTC)

end CFMPA.Sharp
