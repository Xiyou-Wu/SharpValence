import Lean_Code.Proofs.Global.Simplex
import Lean_Code.Proofs.Cover.Trunc

/-! A displacement of a single truncation plane is the signed integral
between its old and new clamped heights in the affine simplex. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian Set Filter Topology MeasureTheory
open scoped Classical

def signCut (k : Idx) : ℝ := if k = 0 then -1 else 1

theorem cut_sign (A : Realization.Gram) (k : Idx) :
    0 < signCut k * grad (A.g k) (coordinate k) := by
  induction k using Fin.cases with
  | zero =>
    simp [signCut,coordinate,grad,A.diag]
    linarith [A.off 0 1 (by decide)]
  | succ j =>
    simp [signCut,coordinate,grad,A.diag]
    linarith [A.off j.succ 0 (Fin.succ_ne_zero j)]

def high (A : Realization.Gram) (k : Idx) (y : Slice) :=
  trunc 0 (roof y) (height (A.g k) (coordinate k) y)

theorem slice_mass (A : Realization.Gram) (k : Idx) (y : Slice) (hy : y ∈ base)
    (f : Param → ℝ) :
    (∫ z, (keep A k).indicator f (line (coordinate k) y z)) =
    signCut k * (∫ z in (if k = 0 then roof y else (0 : ℝ))..high A k y,
      f (line (coordinate k) y z)) := by
  let i := coordinate k
  let s := line i y ⁻¹' keep A k
  have hs : MeasurableSet s := (keep_compact A k).measurableSet.preimage
    (line_cont i continuous_const continuous_id).measurable
  have he : (∫ z, (keep A k).indicator f (line i y z)) = ∫ z in s, f (line i y z) := by
    rw [← integral_indicator hs]
    rfl
  change (∫ z, (keep A k).indicator f (line i y z)) = _
  rw [he]
  have hw := cut_sign A k
  let a := height (A.g k) i y
  have h0 := roof_nonneg y hy
  by_cases hk : k = 0
  · rw [signCut, if_pos hk, neg_one_mul, ← intervalIntegral.integral_symm,if_pos hk]
    have hn : grad (A.g k) i < 0 := by simpa [i,signCut,hk] using hw
    have hei : s = Icc (max 0 a) (roof y) := by
      ext z
      change line i y z ∈ simplex ∧ level (A.g k) (line i y z) ≤ 0 ↔ _
      simp only [line_simplex,hy,true_and,lower_iff i y hn,mem_Icc,max_le_iff,a]
      tauto
    rw [hei]
    by_cases h : a ≤ roof y
    · have eq : high A k y = max 0 a := by
        change max 0 (min (roof y) a) = _
        rw [min_eq_right h]
      rw [eq,intervalIntegral.integral_of_le (max_le h0 h),integral_Icc_eq_integral_Ioc]
    · have eq : high A k y = roof y := by
        change max 0 (min (roof y) a) = _
        rw [min_eq_left (not_le.mp h).le,max_eq_right h0]
      rw [eq,Icc_eq_empty_of_lt ((not_le.mp h).trans_le (le_max_right _ _))]
      simp
  · rw [signCut, if_neg hk, one_mul, if_neg hk]
    have hn : 0 < grad (A.g k) i := by simpa [i,signCut,hk] using hw
    have hei : s = Icc 0 (min (roof y) a) := by
      ext z
      change line i y z ∈ simplex ∧ level (A.g k) (line i y z) ≤ 0 ↔ _
      simp only [line_simplex,hy,true_and,upper_iff i y hn,mem_Icc,le_min_iff,a]
      tauto
    rw [hei]
    by_cases h : 0 ≤ a
    · have eq : high A k y = min (roof y) a := by
        exact max_eq_right (le_min h0 h)
      rw [eq,intervalIntegral.integral_of_le (le_min h0 h),integral_Icc_eq_integral_Ioc]
    · have eq : high A k y = 0 := max_eq_left ((min_le_right _ a).trans (not_le.mp h).le)
      rw [eq,Icc_eq_empty_of_lt ((min_le_right _ _).trans_lt (not_le.mp h))]
      simp

theorem shell_mass (A B : Realization.Gram) (k : Idx) {f : Param → ℝ} (hf : Continuous f) :
    (∫ p in keep B k, f p) - (∫ p in keep A k, f p) =
    signCut k * (∫ y in base, ∫ z in high A k y..high B k y, f (line (coordinate k) y z)) := by
  let i := coordinate k
  have hi (C : Realization.Gram) : Integrable ((keep C k).indicator f) :=
    (hf.continuousOn.integrableOn_compact (keep_compact C k)).integrable_indicator
      (keep_compact C k).measurableSet
  rw [← integral_indicator (keep_compact A k).measurableSet,
    ← integral_indicator (keep_compact B k).measurableSet,← integral_sub (hi B) (hi A),
    by_lines i (d := fun p => (keep B k).indicator f p - (keep A k).indicator f p) ((hi B).sub (hi A)),← integral_const_mul,← integral_indicator base_compact.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  have hline (C : Realization.Gram) : Integrable (fun z => (keep C k).indicator f (line i y z)) := by
    have hm : IsCompact (line i y ⁻¹' keep C k) := by
      refine IsCompact.of_isClosed_subset (isCompact_Icc (a := 0) (b := roof y))
        ((keep_compact C k).isClosed.preimage (line_cont i continuous_const continuous_id)) ?_
      exact fun _ h => ((line_simplex _ _ _).mp h.1).2
    exact (((hf.comp (line_cont i continuous_const continuous_id)).continuousOn.integrableOn_compact hm).integrable_indicator hm.measurableSet)
  rw [integral_sub (hline B) (hline A)]
  by_cases hy : y ∈ base
  · rw [indicator_of_mem hy]
    simp only [i,slice_mass _ k y hy]
    have hc := hf.comp (line_cont (coordinate k) (continuous_const (y := y)) continuous_id)
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (if k = 0 then roof y else 0) (high A k y) (μ := MeasureTheory.volume))
      (hc.intervalIntegrable _ (high B k y))
    simp only [Function.comp_apply,id_eq] at h
    linarith only [congrArg (fun r => signCut k * r) h]
  · have hh (C : Realization.Gram) (z : ℝ) : line i y z ∉ keep C k :=
      fun h => hy ((line_simplex _ _ _).mp h.1).1
    simp [indicator_of_notMem hy,indicator_of_notMem (hh _ _)]

end CFMPA.Density.Flux
