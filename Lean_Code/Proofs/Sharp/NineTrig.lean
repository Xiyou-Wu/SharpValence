import Lean_Code.Foundations.Geometry.Gram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace CFMPA.Sharp
open Real Set

private theorem from_derivative {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) (h0 : 0 ≤ f 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn
      (fun t _ => (h t).hasDerivWithinAt) (fun t ht => hg t (interior_subset ht))
  exact h0.trans (hm (left_mem_Ici) hx hx)

private theorem sin_lo (x : ℝ) (hx : 0 ≤ x) : x - x^3/6 ≤ sin x := by
  apply sub_nonneg.mp
  apply from_derivative (f := fun t => sin t - (t - t^3/6))
    (g := fun t => cos t - (1 - t^2/2)) _ _ _ hx
  · intro t
    convert (hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub
      (((hasDerivAt_id' t).pow 3).div_const 6)) using 1
    ring
  · exact fun _ _ => sub_nonneg.mpr one_sub_sq_div_two_le_cos
  · norm_num

private theorem cos_hi (x : ℝ) (hx : 0 ≤ x) : cos x ≤ 1 - x^2/2 + x^4/24 := by
  apply sub_nonneg.mp
  apply from_derivative (f := fun t => 1 - t^2/2 + t^4/24 - cos t)
    (g := fun t => sin t - (t - t^3/6)) _ _ _ hx
  · intro t
    convert (((((hasDerivAt_id' t).pow 2).div_const 2).const_sub 1).add
      (((hasDerivAt_id' t).pow 4).div_const 24)).sub (hasDerivAt_cos t) using 1
    ring
  · exact fun t ht => sub_nonneg.mpr (sin_lo t ht)
  · norm_num

theorem sin_hi (x : ℝ) (hx : 0 ≤ x) : sin x ≤ x - x^3/6 + x^5/120 := by
  apply sub_nonneg.mp
  apply from_derivative (f := fun t => t - t^3/6 + t^5/120 - sin t)
    (g := fun t => 1 - t^2/2 + t^4/24 - cos t) _ _ _ hx
  · intro t
    convert (((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)).add
      (((hasDerivAt_id' t).pow 5).div_const 120)).sub (hasDerivAt_sin t) using 1
    ring
  · exact fun t ht => sub_nonneg.mpr (cos_hi t ht)
  · norm_num

theorem cos_lo (x : ℝ) (hx : 0 ≤ x) : 1 - x^2/2 + x^4/24 - x^6/720 ≤ cos x := by
  apply sub_nonneg.mp
  apply from_derivative (f := fun t => cos t - (1 - t^2/2 + t^4/24 - t^6/720))
    (g := fun t => t - t^3/6 + t^5/120 - sin t) _ _ _ hx
  · intro t
    convert (hasDerivAt_cos t).sub ((((((hasDerivAt_id' t).pow 2).div_const 2).const_sub 1).add
      (((hasDerivAt_id' t).pow 4).div_const 24)).sub
      (((hasDerivAt_id' t).pow 6).div_const 720)) using 1
    ring
  · exact fun t ht => sub_nonneg.mpr (sin_hi t ht)
  · norm_num

theorem cos_6796 : 7/9 < cos (6796/10000) := by
  exact lt_of_lt_of_le (by norm_num) (cos_lo (6796/10000) (by norm_num))

theorem small_slope {a : ℝ} (ha : 6796/10000 ≤ a) (hb : a ≤ 85/100) :
    7/9 - cos a ≤ 76/100 * (a - 6796/10000) := by
  have hm : MonotoneOn (fun t => cos t + (76/100)*t) (Icc 0 (85/100)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => -sin t + 76/100) (by fun_prop)
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      convert (hasDerivAt_cos t).add ((hasDerivAt_id' t).const_mul (76/100)) using 1
      ring
    · intro t ht
      have hh : t ∈ Icc (0:ℝ) (85/100) := interior_subset ht
      have h := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hh.1,Real.pi_pos])
        (by linarith [Real.pi_gt_three]) hh.2
      linarith [sin_hi (85/100) (by norm_num)]
  have he := hm (a := 6796/10000) (b := a) (by constructor <;> norm_num)
    ⟨by linarith,hb⟩ ha
  dsimp only at he
  linarith [cos_6796]

end CFMPA.Sharp
