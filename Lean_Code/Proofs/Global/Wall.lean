import Lean_Code.Proofs.Cover.Hit
import Lean_Code.Proofs.Cover.Integral

/-! The derivative of the signed layer is the negative normal velocity
integral, with the homogeneous delta measure on each face. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian Set Filter Topology MeasureTheory Real
open scoped Classical

def shell (x v : Six) (k : Idx) (f : ℝ → Param → ℝ) (t : ℝ) : ℝ :=
  signCut k * (∫ y in base, ∫ z in
    trunc 0 (roof y) (moveH x v k 0 y)..trunc 0 (roof y) (moveH x v k t y),
      f t (line (coordinate k) y z))

theorem move_sign (A : Realization.Gram) (k : Idx) :
    signCut k / grad (A.g k) (coordinate k) = 1 / |grad (A.g k) (coordinate k)| := by
  have hh := cut_sign A k
  by_cases hk : k = 0
  · rw [signCut,if_pos hk] at hh ⊢
    rw [abs_of_neg (show grad (A.g k) (coordinate k) < 0 by linarith),div_neg_eq_neg_div]
    ring
  rw [signCut,if_neg hk] at hh ⊢
  rw [abs_of_pos (show 0 < grad (A.g k) (coordinate k) by linarith)]

theorem shell_deriv (x : Six) (hx : x ∈ domain) (v : Six) (k : Idx)
    (f : ℝ → Param → ℝ) (hc : Continuous (Function.uncurry f))
    (hf : ∀ p ∈ region (shape x hx.1), f 0 p = density (shape x hx.1) p) :
    let A := shape x hx.1
    HasDerivAt (shell x v k f)
      (integral A (A.g k) (coordinate k)
        (fun p => -(density A p * level (gramD x v k) p))) 0 := by
  let A := shape x hx.1
  let i := coordinate k
  let S := graph (A.g k) i ⁻¹' region A
  let g (y : Slice) := -(density A (graph (A.g k) i y) *
    level (gramD x v k) (graph (A.g k) i y)) / |grad (A.g k) i|
  have hm := (moving_integral base base_compact (fun _ => 0) roof continuous_const roof_cont
    roof_nonneg (moveH x v k) (moveD x v k) (moveH_cont x v k) (moveD_cont x v k)
    (moveH_deriv x v k) (move_ae x hx v k)
    (fun t y z => f t (line i y z))
    (hc.comp (show Continuous (fun p : ℝ × Slice × ℝ =>
      (p.1,line i p.2.1 p.2.2)) from continuous_fst.prodMk
      (line_cont i (by fun_prop) (by fun_prop))))).const_mul (signCut k)
  have he : S ⊆ base := fun y h => ((hit_iff A k y).mp h).1
  dsimp only
  convert hm using 1
  rw [integral,← integral_div,← integral_const_mul]
  change (∫ y in S, g y) = _
  rw [← Set.inter_eq_self_of_subset_right he,← setIntegral_indicator (compact_graph A (A.g k) i).measurableSet]
  apply integral_congr_ae
  filter_upwards [move_ae x hx v k, ae_restrict_mem base_compact.measurableSet] with y hn hy
  have hh : moveH x v k 0 y = height (A.g k) i y := by
    simp only [moveH,zero_smul,add_zero,lengthGram_shape x hx.1]; rfl
  have hiff : y ∈ S ↔ moveH x v k 0 y ∈ Ioo 0 (roof y) := by
    change graph (A.g k) (coordinate k) y ∈ region A ↔ _
    rw [hit_iff, and_iff_right hy,← show moveH x v k 0 y = height (A.g k) (coordinate k) y from hh]
    exact ⟨fun h => ⟨h.1.lt_of_ne hn.1.symm,h.2.lt_of_ne hn.2⟩,fun h => ⟨h.1.le,h.2.le⟩⟩
  by_cases h : y ∈ S
  · rw [indicator_of_mem h,if_pos (hiff.mp h)]
    have hd : moveD x v k 0 y = -level (gramD x v k) (graph (A.g k) i y) /
        grad (A.g k) i := by
      simp only [moveD,zero_smul,add_zero,lengthGram_shape x hx.1]; rfl
    rw [hd,hh,← show graph (A.g k) i y = line i y (height (A.g k) i y) from rfl, hf _ h]
    unfold g
    have hs : signCut k / grad (A.g k) i = 1 / |grad (A.g k) i| := move_sign A k
    linear_combination (density A (graph (A.g k) i y) *
      level (gramD x v k) (graph (A.g k) i y)) * hs
  · rw [indicator_of_notMem h,if_neg (hiff.not.mp h),mul_zero]

end CFMPA.Density.Flux
