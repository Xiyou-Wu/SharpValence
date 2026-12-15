import Lean_Code.Foundations.Annulus.Packing
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-! R1 §4. Use one ambient Lebesgue measure for all disks and the annulus. -/
namespace CFMP7.Annulus
open Real MeasureTheory Set Metric
noncomputable section

def density (z : ℂ) : ℝ := (‖z‖^2)⁻¹

private theorem angular_shift (c : ℂ) (t : ℝ) :
    (∫ θ in Ioo (-π) π, density (circleMap c t θ)) =
      (∫ θ in 0..2*π, density (circleMap c t θ)) := by
  have he := ((periodic_circleMap c t).comp density).intervalIntegral_add_eq (-π) 0
  rw [zero_add, show -π + 2*π = π by ring, intervalIntegral.integral_of_le
    (by linarith [pi_pos] : -π ≤ π)] at he
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact he

private theorem translate (f : ℂ → ℝ) (c : ℂ) :
    (∫ z, f (c+z)) = ∫ z, f z := by
  have h : MeasurableEmbedding fun z : ℂ => c + z :=
    (MeasurableEquiv.addLeft c).measurableEmbedding
  rw [← h.integral_map, map_add_left_eq_self]

private theorem on_rectangle {c : ℂ} {a b : ℝ}
    (hne : ∀ t ∈ Icc a b, ∀ θ, circleMap c t θ ≠ 0) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * density (circleMap c p.1 p.2))
      (Ioo a b ×ˢ Ioo (-π) π) (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × ℝ => circleMap c p.1 p.2) := by
    unfold circleMap
    fun_prop
  have hd : ContinuousOn (fun p : ℝ × ℝ => p.1 * density (circleMap c p.1 p.2))
      (Icc a b ×ˢ Icc (-π) π) := by
    exact continuous_fst.continuousOn.mul ((hc.norm.pow 2).continuousOn.inv₀
      (fun p hp => pow_ne_zero _ (norm_ne_zero_iff.mpr (hne p.1 hp.1 p.2))))
  exact (hd.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private theorem polar_slice {c : ℂ} {a b : ℝ} {S : Set ℂ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hs : MeasurableSet S)
    (hS : ∀ t : ℝ, 0 < t → ∀ θ, circleMap c t θ ∈ S ↔ t ∈ Ioo a b)
    (hne : ∀ t ∈ Icc a b, ∀ θ, circleMap c t θ ≠ 0) :
    (∫ z in S, density z) =
      (∫ t in a..b, t * (∫ θ in 0..2*π, density (circleMap c t θ))) := by
  let T := Ioo a b ×ˢ Ioo (-π) π
  have ht : T ⊆ polarCoord.target := fun _ h => ⟨ha.trans_lt h.1.1, h.2⟩
  have he (p : ℝ × ℝ) : c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := by
    simp [circleMap, Complex.exp_mul_I]
  rw [← integral_indicator hs, ← translate _ c, ← Complex.integral_comp_polarCoord_symm]
  simp only [he, smul_eq_mul]
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero polarCoord.open_target.measurableSet ht
    (fun p hp => by
      rw [Set.indicator_of_notMem (fun hm => hp.2 ⟨(hS _ hp.1.1 _).mp hm, hp.1.2⟩), mul_zero])]
  calc
    _ = ∫ p in T, p.1 * density (circleMap c p.1 p.2) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p hp
      dsimp only
      rw [Set.indicator_of_mem ((hS _ (ha.trans_lt hp.1.1) _).mpr hp.1)]
    _ = _ := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ (on_rectangle hne),
        intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      dsimp only
      rw [integral_const_mul, angular_shift]

/-- Equality for the open disk, including the angular branch-cut correction. -/
theorem diskIntegral_eq {c : ℂ} {r : ℝ} (hr : 0 < r) (h : r < ‖c‖) :
    diskIntegral c r = ∫ z in ball c r, density z := by
  symm
  apply polar_slice le_rfl hr.le measurableSet_ball
  · intro t ht θ
    simp [mem_ball, dist_eq_norm, circleMap_sub_center, abs_of_pos ht, ht]
  · intro t ht θ hz
    have hh := circleMap_mem_closedBall c ht.1 θ
    rw [hz, mem_closedBall, dist_zero_left] at hh
    exact (h.trans_le hh).not_ge ht.2

def openBand (H : ℝ) : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < exp H}

theorem integrable_band (H : ℝ) : IntegrableOn density (openBand H) := by
  let K := closedBall (0 : ℂ) (exp H) ∩ {z | 1 ≤ ‖z‖}
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hc : ContinuousOn density K :=
    (continuous_norm.pow 2).continuousOn.inv₀
      (fun z hz => pow_ne_zero _ (lt_of_lt_of_le zero_lt_one hz.2).ne')
  apply (hc.integrableOn_compact hk).mono_set
  intro z hz
  exact ⟨by rw [mem_closedBall, dist_zero_right]; exact hz.2.le, hz.1.le⟩

theorem integral_band {H : ℝ} (hH : 0 < H) :
    (∫ z in openBand H, density z) = 2*π*H := by
  have hh : 1 ≤ exp H := (Real.one_lt_exp_iff.mpr hH).le
  have hS : MeasurableSet (openBand H) :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hmem : ∀ t : ℝ, 0 < t → ∀ θ, circleMap 0 t θ ∈ openBand H ↔ t ∈ Ioo 1 (exp H) := by
    intro t ht θ
    simp [openBand, abs_of_pos ht]
  have hne : ∀ t ∈ Icc 1 (exp H), ∀ θ, circleMap 0 t θ ≠ 0 := by
    intro t ht θ
    apply norm_pos_iff.mp
    rw [norm_circleMap_zero, abs_of_pos (zero_lt_one.trans_le ht.1)]
    exact zero_lt_one.trans_le ht.1
  rw [polar_slice zero_le_one hh hS hmem hne]
  have hp (t : ℝ) (ht : t ∈ uIcc 1 (exp H)) : 0 < t := by
    rw [uIcc_of_le hh] at ht
    exact zero_lt_one.trans_le ht.1
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 (exp H) :=
    (continuousOn_id.inv₀ (fun t ht => (hp t ht).ne')).intervalIntegrable
  have hd : ∀ t ∈ uIcc 1 (exp H), HasDerivAt log t⁻¹ t :=
    fun t ht => Real.hasDerivAt_log (hp t ht).ne'
  calc
    _ = ∫ t in (1:ℝ)..exp H, 2 * π * t⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' := hp t ht
      simp only [density, norm_circleMap_zero, abs_of_pos ht', intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, log_exp, log_one, sub_zero]

end
end CFMP7.Annulus
